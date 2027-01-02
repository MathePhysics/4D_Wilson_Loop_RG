module

public import CoreLean.WilsonLoop.Core.CentredMinimiserComparison
public import CoreLean.WilsonLoop.Core.CentredMinimiserPolydisc
public import CoreLean.WilsonLoop.Core.CentredMinimiserReal
public import CoreLean.WilsonLoop.Core.CentredMinimiserRestrict
public import CoreLean.WilsonLoop.Core.ChainBoundaryFieldDecay

/-!
# The boundary field of a minimiser at complex data

Core, `lem:chain-boundary-fields`(i), `eq:chain-boundary-field`: a configuration which is a minimiser of a sequence of domains on a support, at complex data near regular data, has on a smaller support a small boundary field, the quotient of its
averages and of those of the minimiser of the smaller sequence at the mixed data of the configuration.

* `MinimiserConstants.IsMinimalOrbit.exists_hasLayerComparison`: two minimisers about one centre are compared with decay.
* `MinimiserConstants.IsMinimalOrbit.exists_localBoundaryField`: **the boundary field at one bond**: the bound, the holomorphy, and the values at real configurations.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open ChainBoundaryField SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

omit [NeZero N] in
/-- The mixed data on the bonds of `T^{(m+1)}` which meet `Ω` are the coarser field. -/
theorem ChainBoundaryField.mixedData_toComplex_top {S : Scales} (hr : G.IsLogRadius r) {Ω : Finset (Site S.size)} {m : ℕ} {hm : m + 1 ≤ S.k} {V' : GField G (S.cellNum (m + 1))} {V : GField G (S.cellNum m)}
    {d : Fin 4 × Site (S.cellNum (m + 1))} (h : d ∈ S.bondsMeeting (m + 1) hm Ω) : (mixedData S hr Ω m hm V' V).toComplex (m + 1) d.1 d.2 = V'.toConfig d.1 d.2 := by
  rw [Data.toComplex_apply, mixedData_of_mem hm h, (fieldAverage_straightExt S hr le_rfl hm V').1]
  exact ((congrFun₂ (Scales.complexStraightData_of_le hm le_rfl V'.toConfig) d.1 d.2).trans (congrFun₂ (Config.toConfig_gridExt (S.cellsOn le_rfl hm) V').symm d.1 d.2)).symm.trans
    (congrFun₂ (Scales.complexStraightData_self hm V'.toConfig) d.1 d.2)

/-- **The comparison of two minimisers about one centre** in the form which the boundary field uses (Core, `lem:two-moves-comparison`). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_hasLayerComparison [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ δ C c ϱ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < c ∧ ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, 2 ≤ S.mT → K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {V₀ : Data G S} {Z : MinimiserCentre G S}, IsRegularData hr D W.sites V₀ ε →
      D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z → ∀ {V₁ V₂ : ComplexData N S}, (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) (ε / 9) (V₁ i)) →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) (ε / 9) (V₂ i)) →
      HasLayerComparison G D W.sites δ C V₁ V₂ (D.centredMinimiser hG W.sites Z V₁) (D.centredMinimiser hG W.sites Z V₂) := by
  obtain ⟨δ, C, C₁, C₂, c, ϱ, hδ, hC, -, -, hc, H⟩ := hK.exists_relative_centredMinimiser hS
  refine ⟨δ, C, c, ϱ, hδ, hC, hc, ?_⟩
  intro S e he R _ D hmT hD hϱ hM hR heM₁ W ε hε hεc V₀ Z hV₀ hZ V₁ V₂ h₁ h₂ Y hY κ hκ hYκ
  obtain ⟨Hf, w, -, hrel⟩ := H hmT hD hϱ hM hR W hε hεc hV₀ hZ
  exact ⟨_, _, (hrel h₁ h₂ (Y := Y) hY (κ := κ) hκ hYκ).toIsLayerMove⟩

/-- **The boundary field at one bond of a minimiser at complex data** (Core, `lem:chain-boundary-fields`(i), `eq:chain-boundary-field`). Let `Q` be the minimiser of the sequence `D` on `W` at data which are a move by at most `ε` of data `V₀`
regular with the constant `ε`. Let `D'` be a sequence of the order `m + 1` with smaller domains and a support `W' ⊆ W` between the domains `Ω_m` and `Ω_{m+2}` of `D`, and `Ω` a set which is `Ω_{m+1}` on `W'`. At a bond `b` of `T^{(m)}` with its cells in `W'` the
boundary field of `Q`, formed with the minimiser of `D'` on `W'` at the mixed data of `M^{m+1}(Q)` and `M^m(Q)` with the region `Ω`, is at most `Cεe^{-δd/2}`, where `d` bounds the distance of the cells of `b` from the bonds on which the mixed data can
differ from the averages of `Q`. It is holomorphic where `Q` is. At data with values in `G` the configuration `Q` is a gauge field, and the boundary field has its values in `𝔤` and is formed with the minimiser in the axial gauge. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_localBoundaryField [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c C δ ϱ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < δ ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'},
      1 ≤ e → K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R → K.Fits D' → ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) (W' : D'.Support K.eM₁ heM₁ K.R₂), W'.sites ⊆ W.sites → (∀ j, D'.Ω j ⊆ D.Ω j) →
      ∀ {m : ℕ} (hm : m + 1 ≤ S.k) {Ω : Finset (Site S.size)}, D'.Ω (m + 2) = ∅ → D'.Ω (m + 1) ⊆ Ω → (S.cells (m + 1) hm).IsUnion Ω → (∃ hg : 1 + (m + 1) ≤ S.mT + S.k, (S.grid (1 + (m + 1)) hg).IsUnion W'.sites) →
      (∀ x ∈ W'.sites, x ∈ D.Ω m ∧ x ∉ D.Ω (m + 2) ∧ (x ∈ Ω ↔ x ∈ D.Ω (m + 1))) → DistGE (S.L ^ (m + 1)) ((Ω ∩ W'.sites) \ D'.Ω (m + 1)) (W'.sites \ Ω) →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {V₀ : Data G S} {Z : MinimiserCentre G S}, IsRegularData hr D W.sites V₀ ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z →
      ∃ Z' : MinimiserCentre G S, ∀ {V : ComplexData N S}, (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) ε (V i)) →
        ∀ {b : Fin 4 × Site (S.cellNum m)}, b ∈ S.bondsMeeting m (Nat.le_of_succ_le hm) (D'.Ω m) → S.bondCells (Nat.le_of_succ_le hm) b ⊆ W'.sites →
        ∀ {Q : Config N S.size}, Q = D.centredMinimiser hG W.sites Z V →
        (∀ {Sb : ∀ j, j ≤ S.k → Finset (Fin 4 × Site (S.cellNum j))} {d : ℝ},
          (∀ j (hj : j ≤ S.k), ∀ a ∈ D'.layerBonds j hj ∩ S.bondsWithin j hj W'.sites, a ∉ Sb j hj → (j = m + 1 ∧ a ∈ S.bondsMeeting j hj Ω) ∨ (j = m ∧ a ∉ S.bondsMeeting j hj Ω)) →
          (∀ x ∈ S.bondCells (Nat.le_of_succ_le hm) b, ∀ j (hj : j ≤ S.k), ∀ a ∈ Sb j hj, d ≤ D'.siteDist (bc D'.toDomSeq x) ((S.cells j hj).centre a.2)) →
          ‖localBoundary D' hG W'.sites Z' (mixedAverages Ω hm Q) Q (Nat.le_of_succ_le hm) b‖ ≤ C * ε * Real.exp (-(δ / 2 * d))) ∧
        (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : E → Config N S.size} {x : E}, P x = Q → (∀ a ∈ bondsIn W'.sites, AnalyticAt ℂ (fun z ↦ (P z a.1 a.2 : Matrix (Fin N) (Fin N) ℂ)) x) →
          AnalyticAt ℂ (fun z ↦ localBoundary D' hG W'.sites Z' (mixedAverages Ω hm (P z)) (P z) (Nat.le_of_succ_le hm) b) x) ∧
        ∀ V' : Data G S, (∀ i (hi : i ≤ S.k), ∀ a ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, V i a.1 a.2 = V'.toComplex i a.1 a.2) →
          ∃ F : GField G S.size, Q = F.toConfig ∧ localBoundary D' hG W'.sites Z' (mixedAverages Ω hm Q) Q (Nat.le_of_succ_le hm) b ∈ G.lie ∧
          ∀ U : GField G S.size, localBoundary D' hG W'.sites Z' (mixedAverages Ω hm Q) Q (Nat.le_of_succ_le hm) b = boundaryValue 1 1 (fieldAverage S hr m (Nat.le_of_succ_le hm) F b.1 b.2)
            (fieldAverage S hr m (Nat.le_of_succ_le hm) ((axialMinimiser hr D' W'.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v
              (mixedData S hr Ω m hm (fieldAverage S hr (m + 1) hm F) (fieldAverage S hr m (Nat.le_of_succ_le hm) F))).extend U) b.1 b.2) := by
  rcases Nat.eq_zero_or_pos L with hL0 | hL0
  · refine ⟨1, 0, 1, 0, one_pos, le_rfl, one_pos, ?_⟩
    intro S _ e he R _ D e' he' R' _ D' _ hD
    exact absurd S.L_pos (by rw [hD.L_eq, hL0]; exact lt_irrefl 0)
  obtain ⟨c₁, C₁, ϱ₁, hc₁, hC₁, hpoly⟩ := hS.exists_isMinimiserPolydisc hK
  obtain ⟨c₂, C₂, hc₂, hC₂, hconf⟩ := hS.exists_isMovedConfig_centredMinimiser hK
  obtain ⟨c₃, K₃, hc₃, hK₃, havg⟩ := DomainSeq.exists_isMoveOn_complexAverage (N := N) hG L
  obtain ⟨c₄, hc₄, hreal⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  obtain ⟨c₅, A, ϱ₂, hc₅, hA, hres⟩ := hS.exists_centredMinimiser_restrict_eq hK
  obtain ⟨c₆, hc₆, hmix⟩ := exists_mixedAverages_move (N := N) (G := G) hr hG
  obtain ⟨c₇, hc₇, hdev⟩ := DomainSeq.exists_norm_fieldAverage_sub_mixedData_le_on (N := N) hG hr L
  obtain ⟨δ, C, c₈, ϱ₃, hδ, hC, hc₈, hcomp⟩ := hK.exists_hasLayerComparison hS
  obtain ⟨c₉, K₉, hc₉, hK₉, hcbf⟩ := exists_chain_boundary_field (N := N) hG hr L (C := C) (B := 1) hC zero_le_one
  have hCd : 1 ≤ Kd.Cd := Kd.one_le_Cd
  have hCd' : 0 ≤ Kd.Cd' := by linarith only [Kd.one_add_four_mul_Cd_le, hCd]
  have hB₃ : 1 ≤ K.B₃ := K.one_le_B₃
  have hB₃₀ : 0 ≤ K.B₃ := zero_le_one.trans hB₃
  have hB₆ : 0 ≤ Kd.B₆ := Kd.B₆_nonneg
  have hC₁₀ : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hC₂₀ : 0 ≤ C₂ := zero_le_one.trans hC₂
  have hK₃₀ : 0 ≤ K₃ := zero_le_one.trans hK₃
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hregp : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL0
  have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨Cm, hCm⟩ : ∃ x : ℝ, x = max 1 (4 * (59 * Real.sqrt N)) := ⟨_, rfl⟩
  have hCm₀ : 0 ≤ Cm := by rw [hCm]; exact zero_le_one.trans (le_max_left _ _)
  obtain ⟨q, hq⟩ : ∃ x : ℝ, x = (1 + C₂) * Kd.B₆ := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  have hLB : 0 ≤ (L : ℝ) ^ 2 * K.B₃ := by positivity
  have hKq : 0 ≤ K₃ * q := mul_nonneg hK₃₀ hq₀
  have hCB : 0 ≤ Cm * K.B₃ := mul_nonneg hCm₀ hB₃₀
  have hBC : 0 ≤ K.B₃ * C₁ := mul_nonneg hB₃₀ hC₁₀
  obtain ⟨E, hE⟩ : ∃ x : ℝ, x = 2 * ((L : ℝ) ^ 2 * K.B₃) + 9 * A + 9 * (2 * (K₃ * q) + 4 * (Cm * K.B₃)) + 1 := ⟨_, rfl⟩
  have hE₁ : 1 ≤ E := by rw [hE]; linarith only [hLB, hA₀, hKq, hCB]
  have hE₀ : 0 < E := one_pos.trans_le hE₁
  obtain ⟨Mx, hMx⟩ : ∃ x : ℝ, x = 1 + K.B₃ + Kd.Cd' + Kd.B₆ + q + (L : ℝ) ^ 2 * K.B₃ + K.B₃ * C₁ + C₁ + 2 * (Cm * K.B₃) + K₃ * q := ⟨_, rfl⟩
  have hMx₁ : 1 ≤ Mx := by rw [hMx]; linarith only [hB₃₀, hCd', hB₆, hq₀, hLB, hBC, hC₁₀, hCB, hKq]
  have hMx₀ : 0 < Mx := one_pos.trans_le hMx₁
  obtain ⟨cs, hcs, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁, l₁₂⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ c₁ ∧ x ≤ c₂ ∧ x ≤ c₃ ∧ x ≤ c₄ ∧ x ≤ c₅ ∧ x ≤ c₆ ∧ x ≤ c₇ ∧ x ≤ c₈ ∧ x ≤ c₉ ∧ x ≤ K.a₁v ∧ x ≤ regAvgSmallConst G r L ∧ x ≤ 1 / 256 := by
    have ha : 0 < K.a₁v := K.a₁v_pos
    refine ⟨min c₁ (min c₂ (min c₃ (min c₄ (min c₅ (min c₆ (min c₇ (min c₈ (min c₉ (min K.a₁v (min (regAvgSmallConst G r L) (1 / 256))))))))))), by positivity, ?_⟩
    simp only [← le_min_iff, le_refl]
  refine ⟨cs / (Mx * E), K₉ * E, δ, max ϱ₁ (max ϱ₂ ϱ₃), by positivity, by positivity, hδ, ?_⟩
  intro S hmT e he R _ D e' he' R' _ D' he₁ hD hϱ hM hR hD' hϱ' hM' hR' heM₁ W W' hWW hΩΩ m hm Ω htop hsub hΩu hgrid hbetw hdist ε hε hεc V₀ Z hV₀ hZ
  simp only [max_le_iff] at hϱ hϱ'
  rw [le_div_iff₀ (mul_pos hMx₀ hE₀)] at hεc
  obtain ⟨ε₁, hε₁⟩ : ∃ x : ℝ, x = E * ε := ⟨_, rfl⟩
  have hε₁₀ : 0 ≤ ε₁ := by rw [hε₁]; exact mul_nonneg hE₀.le hε
  have hεε : ε ≤ ε₁ := by rw [hε₁]; exact le_mul_of_one_le_left hε hE₁
  have hMε : Mx * ε₁ ≤ cs := by rw [hε₁]; exact (by ring : Mx * (E * ε) = ε * (Mx * E)).trans_le hεc
  -- a multiple of `ε₁`, and of `ε`, with a factor below `Mx` is below all thresholds
  have hx₁ (x : ℝ) (hx : x ≤ Mx) : x * ε₁ ≤ cs := (mul_le_mul_of_nonneg_right hx hε₁₀).trans hMε
  have hx₀ (x : ℝ) (h₀ : 0 ≤ x) (hx : x ≤ Mx) : x * ε ≤ cs := (mul_le_mul_of_nonneg_left hεε h₀).trans (hx₁ x hx)
  have b₁ : ε₁ ≤ cs := (one_mul ε₁).symm.trans_le (hx₁ 1 hMx₁)
  have b₀ : ε ≤ cs := hεε.trans b₁
  have mB₃ : K.B₃ ≤ Mx := by rw [hMx]; linarith only [hB₃₀, hCd', hB₆, hq₀, hLB, hBC, hC₁₀, hCB, hKq]
  have mCd : Kd.Cd' ≤ Mx := by rw [hMx]; linarith only [hB₃₀, hCd', hB₆, hq₀, hLB, hBC, hC₁₀, hCB, hKq]
  have mB₆ : Kd.B₆ ≤ Mx := by rw [hMx]; linarith only [hB₃₀, hCd', hB₆, hq₀, hLB, hBC, hC₁₀, hCB, hKq]
  have mq : q ≤ Mx := by rw [hMx]; linarith only [hB₃₀, hCd', hB₆, hq₀, hLB, hBC, hC₁₀, hCB, hKq]
  have mLB : (L : ℝ) ^ 2 * K.B₃ ≤ Mx := by rw [hMx]; linarith only [hB₃₀, hCd', hB₆, hq₀, hLB, hBC, hC₁₀, hCB, hKq]
  have mBC : K.B₃ * C₁ ≤ Mx := by rw [hMx]; linarith only [hB₃₀, hCd', hB₆, hq₀, hLB, hBC, hC₁₀, hCB, hKq]
  have mC₁ : C₁ ≤ Mx := by rw [hMx]; linarith only [hB₃₀, hCd', hB₆, hq₀, hLB, hBC, hC₁₀, hCB, hKq]
  have mmix : 2 * (Cm * K.B₃) + K₃ * q ≤ Mx := by rw [hMx]; linarith only [hB₃₀, hCd', hB₆, hq₀, hLB, hBC, hC₁₀, hCB, hKq]
  obtain ⟨η, hη⟩ : ∃ x : ℝ, x = ε₁ / 9 := ⟨_, rfl⟩
  have hη₀ : 0 ≤ η := by rw [hη]; positivity
  have hηε : η ≤ ε₁ := by rw [hη]; linarith only [hε₁₀]
  have hLe : S.L = L := hD.L_eq
  have H : D.MinimiserHyp hr W.sites hG K.a₀v K.a₁v K.B₃ := hK.minimiserHyp hD W
  have H' : D'.MinimiserHyp hr W'.sites hG K.a₀v K.a₁v K.B₃ := hK.minimiserHyp hD' W'
  obtain rfl : Z.data = V₀ := hZ.data_eq
  have hmk : m ≤ S.k := Nat.le_of_succ_le hm
  have hanti : Antitone D'.Ω := antitone_nat_of_succ_le D'.Ω_succ_subset
  obtain ⟨hg, hgrid⟩ := hgrid
  have hu₀ : (S.cells m hmk).IsUnion W'.sites := hgrid.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have hu₁ : (S.cells (m + 1) hm).IsUnion W'.sites := hgrid.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have hreg : SupportField.restrict W.sites Z.field ∈ regularFields D W.sites hG (K.B₃ * ε) :=
    hZ.restrict_field ▸ H.axialMinimiser_mem_regularFields _ hε (b₀.trans l₁₀) hV₀
  -- the bonds on which the averages of `T^{(m)}` and `T^{(m+1)}` are read
  have hT₀ (d : Fin 4 × Site (S.cellNum m)) (hd : d ∈ S.bondsWithin m hmk W'.sites) :
      d ∈ S.bondsMeeting m hmk (D.Ω m) ∧ S.bondCells hmk d ⊆ W'.sites :=
    ⟨Scales.mem_bondsMeeting.2 (.inl (hbetw _ (Scales.mem_bondsWithin.1 hd).1).1), S.bondCells_subset hmk hu₀ (Scales.mem_bondsWithin.1 hd).1 (Scales.mem_bondsWithin.1 hd).2⟩
  have hT₁ (d : Fin 4 × Site (S.cellNum (m + 1))) (hd : d ∈ S.bondsWithin (m + 1) hm W'.sites) (ho : d ∈ S.bondsMeeting (m + 1) hm Ω) :
      d ∈ S.bondsMeeting (m + 1) hm (D.Ω (m + 1)) ∧ S.bondCells hm d ⊆ W'.sites :=
    ⟨Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 ho).imp (hbetw _ (Scales.mem_bondsWithin.1 hd).1).2.2.1 (hbetw _ (Scales.mem_bondsWithin.1 hd).2).2.2.1),
      S.bondCells_subset hm hu₁ (Scales.mem_bondsWithin.1 hd).1 (Scales.mem_bondsWithin.1 hd).2⟩
  -- the averages of the field of the centre are real
  have hFreal (i : ℕ) (hi : i ≤ S.k) (d : Fin 4 × Site (S.cellNum i)) (h₁ : d ∈ S.bondsMeeting i hi (D.Ω i)) (h₂ : S.bondCells hi d ⊆ W.sites) :
      (fieldAverage S hr i hi Z.field).toConfig d.1 d.2 = S.complexAverage i hi Z.field.toConfig d.1 d.2 := by
    have h := hreal hLe D H.two_mul_L_le hG (mul_nonneg hB₃₀ hε) ((hx₀ _ hB₃₀ mB₃).trans l₄) hreg rfl Z.field hi d h₁ h₂
    rw [SupportField.extend_restrict] at h
    exact h
  have hblock (i : ℕ) (hi : i ≤ S.k) (d : Fin 4 × Site (S.cellNum i)) (hd : d ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W'.sites) :
      d ∈ S.bondsMeeting i hi (D.Ω i) ∧ S.bondCells hi d ⊆ W.sites := by
    obtain ⟨hdl, hdW⟩ := Finset.mem_inter.1 hd
    exact ⟨Scales.mem_bondsMeeting.2 ((D'.mem_layerBonds.1 hdl).1.imp (fun h ↦ hΩΩ i h) fun h ↦ hΩΩ i h), (H'.containsLayerBlocks i hi d hdl (Scales.mem_bondsWithin.1 hdW).1 (Scales.mem_bondsWithin.1 hdW).2).trans hWW⟩
  -- the centre of the smaller sequence, at the averages of the field
  have hreg' : IsRegularData hr D' W'.sites (Data.averages hr Z.field) ε₁ := by
    have h := isRegularData_averages_extend_of_mem_regularFields hr D' H'.two_mul_L_le (W' := W'.sites) H'.hasCollar D hΩΩ hWW hG (α := K.B₃ * ε) (mul_nonneg hB₃₀ hε)
      (by rw [hLe, ← mul_assoc]; exact (hx₀ _ hLB mLB).trans l₁₁) hreg Z.field
    rw [SupportField.extend_restrict, hLe] at h
    refine h.mono ?_
    rw [hε₁, hE]
    have h₁ : 0 ≤ (9 * A + 9 * (2 * (K₃ * q) + 4 * (Cm * K.B₃)) + 1) * ε := mul_nonneg (by linarith only [hA₀, hKq, hCB]) hε
    linarith only [h₁]
  obtain ⟨Z', hZ'⟩ := D'.exists_isCentreAt (hr := hr) (hG := hG) (W := W'.sites) (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε₁) (Data.averages hr Z.field)
  have hZd : Z'.data = Data.averages hr Z.field := hZ'.data_eq
  have hregZ' : SupportField.restrict W'.sites Z'.field ∈ regularFields D' W'.sites hG (K.B₃ * ε₁) :=
    hZ'.restrict_field ▸ H'.axialMinimiser_mem_regularFields _ hε₁₀ (b₁.trans l₁₀) hreg'
  -- the mixed data of the field differ from its averages by a multiple of `ε`
  have hax (x : Site S.size) (hx : x ∈ W'.sites) (l : ℕ) (hl : l < D.toDomSeq.sc x) : (TransportRule.mean S hr hG).chainStep hr Z.field l x = 1 := by
    have hlm : l + 1 ≤ m + 1 := by
      by_contra! h
      exact (hbetw x hx).2.1 ((D.toDomSeq.mem_iff _ _).2 (by omega))
    have h := H.isAxialGaugeOn_axialMinimiser (TransportRule.mean S hr hG) (hV₀.mono (b₀.trans l₁₀)) x l hl
    rw [← hZ.restrict_field] at h
    refine (chainStep_mean_congr hr hG (hlm.trans hm) (W := W'.sites) (hu₁.of_dvd (Scales.cells_side_dvd_cells _ _ hlm)) (F := Z.field) (F' := (SupportField.restrict W.sites Z.field).extend Z.data.background) ?_ hx).trans h
    intro a ha
    exact (SupportField.extend_of_mem Z.data.background (SupportField.restrict W.sites Z.field) (bondsIn_mono hWW ha)).symm
  have hp (j : ℕ) (hj : j ≤ S.k) (d : Fin 4 × Site (S.cellNum j)) (hd : d ∈ D'.layerBonds j hj ∩ S.bondsWithin j hj W'.sites) :
      ‖((Data.averages hr Z.field).toComplex j d.1 d.2 : Matrix (Fin N) (Fin N) ℂ) - ((mixedData S hr Ω m hm (fieldAverage S hr (m + 1) hm Z.field) (fieldAverage S hr m hmk Z.field)).toComplex j d.1 d.2 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ Cm * (K.B₃ * ε) := by
    obtain ⟨hdl, hdW⟩ := Finset.mem_inter.1 hd
    have hdm := D'.mem_layerBonds.1 hdl
    obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 hdW
    have hp₀ : 0 ≤ Cm * (K.B₃ * ε) := mul_nonneg hCm₀ (mul_nonneg hB₃₀ hε)
    rcases (DomainSeq.le_of_mem_layerBonds htop hdl).lt_or_eq with hjm | rfl
    · have hjm' : j ≤ m := Nat.lt_succ_iff.1 hjm
      have hsmall : Blocks.dinf ((S.cells j hj).centre d.2) ((S.cells j hj).centre (d.2 + unit _ d.1)) ≤ S.L ^ (m + 1) :=
        ((S.cells j hj).dinf_centre_add_unit_le d.2 d.1).trans (Nat.pow_le_pow_right S.L_pos (hjm'.trans m.le_succ))
      have hpos : 0 < S.L ^ (m + 1) := pow_pos S.L_pos _
      have hsc : (S.cells j hj).centre d.2 ∈ Ω ↔ (S.cells j hj).centre (d.2 + unit _ d.1) ∈ Ω := by
        constructor
        · intro h
          by_contra h'
          have := hdist _ (Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨h, hw₁⟩, fun h'' ↦ hdm.2.1 (hanti (by omega : j + 1 ≤ m + 1) h'')⟩) _ (Finset.mem_sdiff.2 ⟨hw₂, h'⟩)
          omega
        · intro h
          by_contra h'
          have := hdist _ (Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨h, hw₂⟩, fun h'' ↦ hdm.2.2 (hanti (by omega : j + 1 ≤ m + 1) h'')⟩) _ (Finset.mem_sdiff.2 ⟨hw₁, h'⟩)
          rw [Blocks.dinf_comm] at this
          omega
      have hi₁ := (hbetw _ hw₁).2.2
      have hi₂ := (hbetw _ hw₂).2.2
      have h := hdev hLe D he₁ m hm (Z := W'.sites) (fun _ ↦ hgrid) (F := Z.field) hax (a := K.B₃ * ε) (mul_nonneg hB₃₀ hε) ((hx₀ _ hB₃₀ mB₃).trans l₇)
        (fun j' _ _ hj' x ν ρ hx ↦ by
          have h := plaqDev_extend_le_of_mem_regularFields D hG (mul_nonneg hB₃₀ hε) hreg Z.field (hj'.trans hm) (x := x) (ν := ν) (ρ := ρ) fun z hz ↦ Finset.mem_inter.2 ⟨hWW (Finset.mem_inter.1 (hx hz)).2, (Finset.mem_inter.1 (hx hz)).1⟩
          rwa [SupportField.extend_restrict] at h)
        hjm' d.1 d.2 (Finset.mem_inter.2 ⟨(hbetw _ hw₁).1, hw₁⟩) (Finset.mem_inter.2 ⟨(hbetw _ hw₂).1, hw₂⟩) (hi₁.symm.trans (hsc.trans hi₂)) (hbetw _ hw₁).2.1 (hbetw _ hw₂).2.1
      rw [← hCm] at h
      have hmd : mixedData S hr Ω m hm (fieldAverage S hr (m + 1) hm Z.field) (fieldAverage S hr m hmk Z.field) j d.1 d.2 =
          mixedData S hr (D.Ω (m + 1)) m hm (fieldAverage S hr (m + 1) hm Z.field) (fieldAverage S hr m hmk Z.field) j d.1 d.2 := by
        by_cases ho : d ∈ S.bondsMeeting j hj Ω
        · rw [mixedData_of_mem hj ho, mixedData_of_mem hj (Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 ho).imp hi₁.1 hi₂.1))]
        · rw [mixedData_of_notMem hj ho, mixedData_of_notMem hj fun h' ↦ ho (Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 h').imp hi₁.2 hi₂.2))]
      rw [Data.toComplex_apply, Data.toComplex_apply, hmd, Data.averages_apply_of_le _ _ hj]
      exact h
    · have ho : d ∈ S.bondsMeeting (m + 1) hj Ω := Scales.mem_bondsMeeting.2 (hdm.1.imp (@hsub _) (@hsub _))
      rw [mixedData_toComplex_top hr ho, Data.toComplex_apply, Data.averages_apply_of_le _ _ hj]
      refine (le_of_eq ?_).trans hp₀
      rw [norm_eq_zero, sub_eq_zero]
      rfl
  refine ⟨Z', ?_⟩
  intro V hV b hb hbW Q hQ
  have hεCd : ε ≤ Kd.Cd * ε := le_mul_of_one_le_left hε hCd
  have hηCd : η ≤ Kd.Cd * ε₁ := hηε.trans (le_mul_of_one_le_left hε₁₀ hCd)
  have hcQ := hconf hmT hD hM hR W hε ((hx₀ _ hCd' mCd).trans l₁₀) ((hx₀ _ hB₃₀ mB₃).trans l₂) hV₀ hZ hε hεCd (b₀.trans l₂) ((hx₀ _ hB₆ mB₆).trans l₂) hV
  rw [← hQ] at hcQ
  have hsumQ : Kd.B₆ * ε + C₂ * (Kd.B₆ * ε) = q * ε := by rw [hq]; ring
  have havQ (i : ℕ) (hi : i ≤ S.k) {T : Finset (Fin 4 × Site (S.cellNum i))} (hT : ∀ d ∈ T, d ∈ S.bondsMeeting i hi (D.Ω i) ∧ S.bondCells hi d ⊆ W.sites) :=
    havg hLe hmT D H.two_mul_L_le (mul_nonneg hB₃₀ hε) ((hx₀ _ hB₃₀ mB₃).trans l₃) hreg (mul_nonneg hB₆ hε) (mul_nonneg hC₂₀ (mul_nonneg hB₆ hε))
      (hsumQ.trans_le ((hx₀ _ hq₀ mq).trans l₃)) hcQ.2 hi (T := T) hT
  have hKqε : 0 ≤ K₃ * (q * ε) := mul_nonneg hK₃₀ (mul_nonneg hq₀ hε)
  -- the mixed averages and the averages are moves of the data of the centre
  have hV₁ (j : ℕ) (hj : j ≤ S.k) : G.IsMoveOn (D'.layerBonds j hj ∩ S.bondsWithin j hj W'.sites) (Z'.data.toComplex j) η (mixedAverages Ω hm Q j) := by
    rw [hZd]
    have h := hmix (D := D') hm (Ω := Ω) (W := W'.sites) htop hsub hu₀ hu₁ hΩu (V := fieldAverage S hr m hmk Z.field) (V' := fieldAverage S hr (m + 1) hm Z.field) (Q := Q)
      (Z := Data.averages hr Z.field) (p := Cm * (K.B₃ * ε)) (η := K₃ * (q * ε)) (mul_nonneg hCm₀ (mul_nonneg hB₃₀ hε)) hKqε
      ((by ring : 2 * (Cm * (K.B₃ * ε)) + K₃ * (q * ε) = (2 * (Cm * K.B₃) + K₃ * q) * ε).trans_le ((hx₀ _ (by linarith only [hCB, hKq]) mmix).trans l₆))
      (fun d hd ↦ by
        have hd' := hT₀ d hd
        obtain ⟨B, hB, hBn, e⟩ := (havQ m hmk (T := {d}) (by simpa using ⟨hd'.1, hd'.2.trans hWW⟩)).2 d (Finset.mem_singleton_self d)
        exact ⟨B, hB, hBn.trans_eq (by rw [hsumQ]), by rw [e, hFreal m hmk d hd'.1 (hd'.2.trans hWW)]⟩)
      (fun d hd ↦ by
        have hd' := hT₁ d (Finset.mem_inter.1 hd).1 (Finset.mem_inter.1 hd).2
        obtain ⟨B, hB, hBn, e⟩ := (havQ (m + 1) hm (T := {d}) (by simpa using ⟨hd'.1, hd'.2.trans hWW⟩)).2 d (Finset.mem_singleton_self d)
        exact ⟨B, hB, hBn.trans_eq (by rw [hsumQ]), by rw [e, hFreal (m + 1) hm d hd'.1 (hd'.2.trans hWW)]⟩)
      hp j hj
    refine h.mono subset_rfl ?_
    rw [hη, hε₁, hE]
    have h₁ : 0 ≤ (2 * ((L : ℝ) ^ 2 * K.B₃) + 9 * A + 1) * ε := mul_nonneg (by linarith only [hLB, hA₀]) hε
    linarith only [h₁]
  have hdata₁ : Z.data = ({ Z with radius := Kd.Cd * ε₁ } : MinimiserCentre G S).data := rfl
  have hZ₁ : D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε₁ Z.data { Z with radius := Kd.Cd * ε₁ } := ⟨rfl, hZ.restrict_field, rfl, hZ.bound_eq⟩
  have hcQ₁ := hconf hmT hD hM hR W hε₁₀ ((hx₁ _ mCd).trans l₁₀) ((hx₁ _ mB₃).trans l₂) (hV₀.mono hεε) hZ₁ hε (hεε.trans (le_mul_of_one_le_left hε₁₀ hCd)) (b₀.trans l₂) ((hx₀ _ hB₆ mB₆).trans l₂) hV
  have hQ₁ : Q = D.centredMinimiser hG W.sites { Z with radius := Kd.Cd * ε₁ } V := hQ.trans (DomainSeq.centredMinimiser_eq_of_radius hdata₁ rfl hcQ.1 hcQ₁.1)
  have hAε : A * (ε + 0) ≤ η := by
    rw [hη, hε₁, hE]
    have h₁ : 0 ≤ (2 * ((L : ℝ) ^ 2 * K.B₃) + 9 * (2 * (K₃ * q) + 4 * (Cm * K.B₃)) + 1) * ε := mul_nonneg (by linarith only [hLB, hKq, hCB]) hε
    linarith only [h₁]
  have hr₂ := hres hmT hD hϱ.2.1 hM hR hD' hϱ'.2.1 hM' hR' W W' hWW hΩΩ hε₁₀ (b₁.trans l₅) (hV₀.mono hεε) hZ₁ hreg' hZ' hε le_rfl (hAε.trans hηε)
    (fun i hi d hd ↦ by
      refine ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.le, ?_⟩
      rw [Scales.complexAverages_of_le _ hi, ← hFreal i hi d (hblock i hi d hd).1 (hblock i hi d hd).2, Data.toComplex_apply, Data.averages_apply_of_le _ _ hi]
      simp [GField.toConfig]) hV
  rw [← hQ₁] at hr₂
  have hV₂ (j : ℕ) (hj : j ≤ S.k) : G.IsMoveOn (D'.layerBonds j hj ∩ S.bondsWithin j hj W'.sites) (Z'.data.toComplex j) η (S.complexAverages Q j) := by
    rw [hZd]
    exact (hr₂.1 j hj).mono subset_rfl hAε
  have hB₆η : Kd.B₆ * η ≤ cs := (mul_le_mul_of_nonneg_left hηε hB₆).trans (hx₁ _ mB₆)
  have hconf' {U : ComplexData N S} (hU : ∀ j (hj : j ≤ S.k), G.IsMoveOn (D'.layerBonds j hj ∩ S.bondsWithin j hj W'.sites) (Z'.data.toComplex j) η (U j)) :=
    hconf hmT hD' hM' hR' W' hε₁₀ ((hx₁ _ mCd).trans l₁₀) ((hx₁ _ mB₃).trans l₂) hreg' hZ' hη₀ hηCd ((hηε.trans b₁).trans l₂) (hB₆η.trans l₂) (hZd ▸ hU)
  have hc₁' := hconf' hV₁
  have hc₂' := hconf' hV₂
  have hsumP : Kd.B₆ * η + C₂ * (Kd.B₆ * η) = q * η := by rw [hq]; ring
  have hsumP' : Kd.B₆ * η + C₂ * (Kd.B₆ * η) ≤ cs := hsumP.trans_le ((mul_le_mul_of_nonneg_left hηε hq₀).trans (hx₁ _ mq))
  have hlayer := hcomp hmT hD' hϱ'.2.2 hM' hR' W' hε₁₀ (b₁.trans l₈) hreg' hZ' (V₁ := mixedAverages Ω hm Q) (V₂ := S.complexAverages Q) (fun j hj ↦ hη ▸ hZd ▸ hV₁ j hj) (fun j hj ↦ hη ▸ hZd ▸ hV₂ j hj)
  have hη₂ : η + η ≤ ε₁ := by rw [hη]; linarith only [hε₁₀]
  have main {Sb : ∀ j, j ≤ S.k → Finset (Fin 4 × Site (S.cellNum j))} {d : ℝ}
      (h₁ : ∀ j (hj : j ≤ S.k), ∀ a ∈ D'.layerBonds j hj ∩ S.bondsWithin j hj W'.sites, a ∉ Sb j hj → (j = m + 1 ∧ a ∈ S.bondsMeeting j hj Ω) ∨ (j = m ∧ a ∉ S.bondsMeeting j hj Ω))
      (h₂ : ∀ x ∈ S.bondCells hmk b, ∀ j (hj : j ≤ S.k), ∀ a ∈ Sb j hj, d ≤ D'.siteDist (bc D'.toDomSeq x) ((S.cells j hj).centre a.2)) :=
    hcbf hLe hmT D' H'.two_mul_L_le (W := W'.sites) (Ω := Ω) hm (Q := Q) (Z := Z') (d := d) (δ := δ) (p := ε₁) (η := 0) (α := K.B₃ * ε₁) (t := Kd.B₆ * η) (s := C₂ * (Kd.B₆ * η)) (η₁ := η) (η₂ := η) (Sb := Sb)
      (mul_nonneg hB₃₀ hε₁₀) ((hx₁ _ mB₃).trans l₉) (mul_nonneg hB₆ hη₀) (mul_nonneg hC₂₀ (mul_nonneg hB₆ hη₀)) (hsumP'.trans l₉) hregZ' hc₁'.2 hc₂'.2 hr₂.2.2 hη₀ hη₀ (hη₂.trans (b₁.trans l₁₂))
      (by rw [one_mul, add_zero]; exact hη₂) hV₁ hV₂ h₁ hδ.le hlayer hb hbW h₂
  have hnear := (main (Sb := fun _ _ ↦ Finset.univ) (d := 0) (fun _ _ a _ ha ↦ absurd (Finset.mem_univ a) ha) fun _ _ _ _ _ _ ↦ D'.siteDist_nonneg _ _).1
  have hP' := hpoly hmT hD' hϱ'.1 hM' hR' W' hε₁₀ (b₁.trans l₁) hreg' hZ' hη₀ hηCd
  refine ⟨fun {Sb d} h₁ h₂ ↦ ?_, fun {E'} _ _ {P x} hPx hP ↦ ?_, fun V' hVV' ↦ ?_⟩
  · refine (main h₁ h₂).2.trans_eq ?_
    rw [hε₁, add_zero]
    ring
  · refine analyticAt_localBoundary (D := D') (W := W'.sites) (Q := P) (x := x) (a := K.a₀v) htop hsub hP'.Ω_one_subset hu₀ hu₁ hΩu hbW hP ?_ ?_ ?_ ?_ ?_
    · intro d hd
      have hd' := hT₀ d hd
      exact ⟨hd'.2, hPx ▸ (havQ m hmk (T := {d}) (by simpa using ⟨hd'.1, hd'.2.trans hWW⟩)).1 d (Finset.mem_singleton_self d)⟩
    · intro d hd ho
      have hd' := hT₁ d hd ho
      exact ⟨hd'.2, hPx ▸ (havQ (m + 1) hm (T := {d}) (by simpa using ⟨hd'.1, hd'.2.trans hWW⟩)).1 d (Finset.mem_singleton_self d)⟩
    · exact hPx ▸ hc₁'.1
    · rw [hPx]
      exact (havg hLe hmT D' H'.two_mul_L_le (mul_nonneg hB₃₀ hε₁₀) ((hx₁ _ mB₃).trans l₃) hregZ' (mul_nonneg hB₆ hη₀) (mul_nonneg hC₂₀ (mul_nonneg hB₆ hη₀)) (hsumP'.trans l₃) hc₁'.2 hmk (T := {b})
        (by simpa using ⟨hb, hbW⟩)).1 b (Finset.mem_singleton_self b)
    · rw [hPx]
      exact hnear.trans_lt hr.lt_one
  · -- at real data the configuration is a gauge field with regular averages
    have hVreg : IsRegularData hr D W.sites V' (C₁ * ε) := (hpoly hmT hD hϱ.1 hM hR W hε (b₀.trans l₁) hV₀ hZ hε hεCd).regular (V := V') fun i hi a ha ↦ by
      obtain ⟨B, hB, hBn, e⟩ := hV i hi a ha
      exact ⟨B, hB, hBn, (hVV' i hi a ha).symm.trans e⟩
    have hC₁ε : C₁ * ε ≤ K.a₁v := (hx₀ _ hC₁₀ mC₁).trans l₁₀
    have hC₁ε₁ : C₁ * ε₁ ≤ K.a₁v := (hx₁ _ mC₁).trans l₁₀
    obtain ⟨F, hF, hFW⟩ := hZ.exists_centredMinimiser_eq hS hK hD hM hR W hε ((hx₀ _ hCd' mCd).trans l₁₀) hV₀ (V := V) (V' := V') (fun i hi a ha haW ↦ hVV' i hi a (Finset.mem_inter.2 ⟨ha, haW⟩)) (hVreg.mono hC₁ε) hcQ.1
    rw [← hQ] at hF
    have hFreg : SupportField.restrict W.sites F ∈ regularFields D W.sites hG (K.B₃ * (C₁ * ε)) := hFW ▸ H.axialMinimiser_mem_regularFields _ (mul_nonneg hC₁₀ hε) hC₁ε hVreg
    have hFav (i : ℕ) (hi : i ≤ S.k) (d : Fin 4 × Site (S.cellNum i)) (h₁ : d ∈ S.bondsMeeting i hi (D.Ω i)) (h₂ : S.bondCells hi d ⊆ W.sites) :
        S.complexAverage i hi Q d.1 d.2 = (fieldAverage S hr i hi F).toConfig d.1 d.2 := by
      have h := hreal hLe D H.two_mul_L_le hG (mul_nonneg hB₃₀ (mul_nonneg hC₁₀ hε)) (by rw [← mul_assoc]; exact (hx₀ _ hBC mBC).trans l₄) hFreg rfl F hi d h₁ h₂
      rw [SupportField.extend_restrict] at h
      rw [hF]
      exact h.symm
    obtain ⟨Md, hMd⟩ : ∃ X : Data G S, X = mixedData S hr Ω m hm (fieldAverage S hr (m + 1) hm F) (fieldAverage S hr m hmk F) := ⟨_, rfl⟩
    have hMdQ (j : ℕ) (hj : j ≤ S.k) (d : Fin 4 × Site (S.cellNum j)) (hd : d ∈ D'.layerBonds j hj) (hdW : d ∈ S.bondsWithin j hj W'.sites) : mixedAverages Ω hm Q j d.1 d.2 = Md.toComplex j d.1 d.2 := by
      rw [hMd]
      exact mixedAverages_of_real_on hr htop hsub hu₀ hu₁ hΩu (fun a ha ↦ hFav m hmk a (hT₀ a ha).1 ((hT₀ a ha).2.trans hWW)) (fun a ha ho ↦ hFav (m + 1) hm a (hT₁ a ha ho).1 ((hT₁ a ha ho).2.trans hWW)) hd hdW
    have hMdm (j : ℕ) (hj : j ≤ S.k) : G.IsMoveOn (D'.layerBonds j hj ∩ S.bondsWithin j hj W'.sites) (Z'.data.toComplex j) η (Md.toComplex j) := fun d hd ↦ by
      obtain ⟨B, hB, hBn, e⟩ := hV₁ j hj d hd
      exact ⟨B, hB, hBn, (hMdQ j hj d (Finset.mem_inter.1 hd).1 (Finset.mem_inter.1 hd).2).symm.trans e⟩
    have hMdreg : axialMinimiser hr D' W'.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Md ∈ regularFields D' W'.sites hG (K.B₃ * (C₁ * ε₁)) :=
      H'.axialMinimiser_mem_regularFields _ (mul_nonneg hC₁₀ hε₁₀) hC₁ε₁ (hP'.regular hMdm)
    have hPav (U : GField G S.size) : S.complexAverage m hmk (D'.centredMinimiser hG W'.sites Z' (mixedAverages Ω hm Q)) b.1 b.2 =
        ((fieldAverage S hr m hmk ((axialMinimiser hr D' W'.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Md).extend U) b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
      have hcong : D'.centredMinimiser hG W'.sites Z' (mixedAverages Ω hm Q) = D'.centredMinimiser hG W'.sites Z' Md.toComplex := DomainSeq.centredMinimiser_congr hMdQ
      have hEq : EqOnBondsIn (S.bondCells hmk b) (D'.centredMinimiser hG W'.sites Z' Md.toComplex) ((axialMinimiser hr D' W'.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Md).extend U).toConfig := by
        intro a ha
        have haW : a ∈ bondsIn W'.sites := bondsIn_mono hbW ha
        rw [hP'.real hMdm haW, GField.toConfig, SupportField.extend_of_mem _ _ haW]
      rw [hcong, Scales.complexAverage_congr hEq]
      have h := hreal hLe D' H'.two_mul_L_le hG (mul_nonneg hB₃₀ (mul_nonneg hC₁₀ hε₁₀)) (by rw [← mul_assoc]; exact (hx₁ _ mBC).trans l₄) hMdreg (SupportField.restrict_extend U _) U hmk b hb hbW
      exact h.symm
    have hbm : b ∈ S.bondsMeeting m hmk (D.Ω m) := Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hb).imp (fun h ↦ hΩΩ m h) fun h ↦ hΩΩ m h)
    have hQb := hFav m hmk b hbm (hbW.trans hWW)
    refine ⟨F, hF, localBoundary_mem_lie hr (by rw [hQb]; exact Subtype.prop _) (by rw [hPav 1]; exact Subtype.prop _) hnear, fun U ↦ ?_⟩
    rw [localBoundary, hQb, hPav U, hMd]
    rfl

end CoreLean.WilsonLoop

end
