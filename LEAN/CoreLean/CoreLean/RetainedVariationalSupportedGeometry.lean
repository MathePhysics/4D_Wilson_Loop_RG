module

public import CoreLean.RetainedVariationalSupportedChart

@[expose] public section

/-! Locality of the physical constraint chart at the scale-zero boundary. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  LatticePaths BlockFormDirichlet LayerBump RetainedGauge RetainedAxialRepresentative
  AverageHolo WalkLocal SFBounds SmallFieldBlocks PairConcrete
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "a₁" => sp S.L S.k 1

omit [NeZero N] in
theorem support_config_restrict (W : Set Fine) (U : SupportedConfig S W N) :
    restrictSupport S W (supportedConfigValue S W U) = U := by
  funext b
  exact dite_eq_left b.property

omit [NeZero N] in
theorem support_config_value_on (W : Set Fine) (U : Cfg) (μ : Fin 4) (x : Fine)
    (hx : x ∈ bondsOf W μ) : supportedConfigValue S W (restrictSupport S W U) μ x = U μ x :=
  dite_eq_left hx

omit [NeZero N] in
theorem supportedConfigValue_isGField (G : GaugeGroup N) (W : Set Fine) (U : SupportedConfig S W N)
    (hU : ∀ b, U b ∈ G.carrier) : LatticeKappa.IsGField G (supportedConfigValue S W U) := by
  intro μ x
  unfold supportedConfigValue
  split
  · exact hU _
  · exact G.carrier.one_mem

theorem support_pair_chart_cover {W : Set Fine} (hW : SupportCollar S W) (p : BPt S)
    (hp : 1 ≤ p.val.1) {x : Fine} (hx : S.ef x ∈ S.Ω (p.val.1 - 1))
    (hd : dist (S.ef x) p.val.2 ≤ 2 * sp S.L S.k p.val.1) : x ∈ W := by
  by_cases h₁ : p.val.1 = 1
  · have hy : p.val.2 ∈ S.Ω p.val.1 := p.property.2.1.1
    rw [h₁] at hy hd
    exact hW x p.val.2 hy hd
  · have hy := S.Ω_anti (show 1 ≤ p.val.1 - 1 by omega) hx
    exact hW x (S.ef x) hy (by
      rw [dist_self]
      exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos 1).le)

private theorem support_determining_neighbour {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (p : BPt S) (hp : 0 < p.val.1)
    {x y : Fine} (hx : S.ef x ∈ S.Δy p.val) (hy : dist (S.ef y) (S.ef x) ≤ a0 S) : y ∈ W := by
  have hP : p.val.2 ∈ S.Ω p.val.1 := p.property.2.1.1
  have hNear := S.mem_Δ_dist hx
  have ha : a0 S ≤ a₁ := by
    simpa only [sp, pow_zero, one_mul, a0] using S.sp_mono (Nat.zero_le 1)
  by_cases h₁ : p.val.1 = 1
  · rw [h₁] at hP hNear
    refine hW y p.val.2 hP ((dist_triangle (S.ef y) (S.ef x) p.val.2).trans ?_)
    linarith only [hy, hNear, ha, (a0_pos S).le]
  · have hx' : S.ef x ∈ S.Ω (p.val.1 - 1) :=
      S.layer_bonds_i_two hRM p.property.1 hP
        (hNear.trans (by linarith only [Lattices.sp_pos (k := S.k) S.Lpos p.val.1]))
    exact hW y (S.ef x) (S.Ω_anti (show 1 ≤ p.val.1 - 1 by omega) hx')
      (hy.trans (by linarith only [ha, (a0_pos S).le]))

theorem support_off_bond_determining_zero {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (μ : Fin 4) (x : Fine) (hx : x ∉ bondsOf W μ) :
    (determiningBlockOfFine S x).val.1 = 0 ∧
      (determiningBlockOfFine S (x + unit _ μ)).val.1 = 0 := by
  have hd := support_neighbor_dist S x μ
  have hrev : dist (S.ef x) (S.ef (x + unit _ μ)) ≤ a0 S := by rwa [dist_comm]
  constructor
  · by_contra hn
    have hp := Nat.pos_of_ne_zero hn
    have hBlock := mem_determiningBlockOfFine S x
    exact hx ⟨support_determining_neighbour S hW hRM _ hp hBlock (by simpa using (a0_pos S).le),
      support_determining_neighbour S hW hRM _ hp hBlock hd⟩
  · by_contra hn
    have hp := Nat.pos_of_ne_zero hn
    have hBlock := mem_determiningBlockOfFine S (x + unit _ μ)
    exact hx ⟨support_determining_neighbour S hW hRM _ hp hBlock hrev,
      support_determining_neighbour S hW hRM _ hp hBlock (by simpa using (a0_pos S).le)⟩

theorem support_off_site_determining_zero {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (x : Fine) (hx : x ∉ W) :
    (determiningBlockOfFine S x).val.1 = 0 :=
  (support_off_bond_determining_zero S hW hRM 0 x (fun h => hx h.1)).1

omit [NeZero N] in
theorem axialRepresentative_scale_zero (U V : Cfg) (x : Fine)
    (hx : (determiningBlockOfFine S x).val.1 = 0) : axialRepresentative S .mean U V x = 1 := by
  rw [axialRepresentative, axialBlockRepresentative, Axial.rep_of_ge hx.le]

omit [NeZero N] in
theorem support_gauge_extension (W : Set Fine) (U : Cfg) (u : Fine → GLN)
    (hU : ∀ μ x, x ∉ bondsOf W μ → U μ x = 1)
    (hu : ∀ μ x, x ∉ bondsOf W μ → u x = 1 ∧ u (x + unit _ μ) = 1) :
    supportedConfigValue S W (restrictSupport S W (U.gauge u)) = U.gauge u := by
  funext μ x
  by_cases hx : x ∈ bondsOf W μ
  · exact support_config_value_on S W _ μ x hx
  · have hb : (μ, x) ∉ supportBondSet S W := hx
    simp only [supportedConfigValue, dite_eq_right hb, Config.gauge, hU μ x hx, (hu μ x hx).1,
      (hu μ x hx).2, _root_.inv_one, mul_one]

theorem support_chartMove_extension {G : GaugeGroup N} {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : SupportedConfig S W N)
    {A : Form} (hA : IsSupportedRealForm S G W A) :
    let Ψ := constraintChartMove S (supportedConfigValue S W U) A
    supportedConfigValue S W (restrictSupport S W Ψ) = Ψ := by
  let U₀ := supportedConfigValue S W U
  let V := moveC U₀ (aC S • A)
  let u := principalAdmissibleTransformation S .mean U₀ V
  change supportedConfigValue S W (restrictSupport S W (V.gauge u)) = V.gauge u
  apply support_gauge_extension
  · intro μ x hx
    have hb : (μ, x) ∉ supportBondSet S W := hx
    simp only [V, U₀, moveC, Pi.smul_apply, hA.2 μ x hx, smul_zero, expU_zero, one_mul,
      supportedConfigValue, dite_eq_right hb]
  · intro μ x hx
    obtain ⟨h₁, h₂⟩ := support_off_bond_determining_zero S hW hRM μ x hx
    exact ⟨principalAdmissibleTransformation_scale_zero S U₀ V _ h₁ _ (mem_determiningBlockOfFine S x),
      principalAdmissibleTransformation_scale_zero S U₀ V _ h₂ _ (mem_determiningBlockOfFine S _)⟩

omit [NeZero N] in
theorem support_relativeAverage_zero_scale {G : GaugeGroup N} {W : Set Fine} (U : Cfg)
    {A : Form} (hA : IsSupportedRealForm S G W A)
    (hX : ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U A c = 0) :
    VanishesOnScaleZero S A := by
  intro c hc
  by_cases h : c ∈ retainedLayerBonds S (S.ef '' W)
  · exact (relativeAverage_scale_zero U A c hc).symm.trans (hX c h)
  · exact hA.2 _ _ (fun hx => h ((support_zero_row_retained S c hc).mpr hx))

omit [NeZero N] in
theorem support_scale_zero_off_active {A : Form} (hA : VanishesOnScaleZero S A)
    (μ : Fin 4) (x : Fine) (hx : (μ, x) ∉ supportInteriorBonds S) : A μ x = 0 := by
  have h := hA (supportZeroBond S μ x hx) rfl
  change A μ (crd S 0 (S.ef x)) = 0 at h
  rwa [crd_zero_emb] at h

/-- The two endpoints of a fine row contain no nontrivial plaquette. -/
theorem no_plaquette_at_scale_zero (c : LBond S) (hc : c.scale = 0)
    (μ ν : Fin 4) (x : Fine) (hμν : μ ≠ ν) :
    ¬PlaqIn (Xc S c.scale (initialFine S c) c.val.2.2 : Set Fine) μ ν x := by
  intro h
  let y := initialFine S c
  let d := c.val.2.2
  have htwo {z : Fine} (hz : z ∈ Xc S c.scale y d) : z = y ∨ z = y + unit _ d := by
    rw [hc, Xc, Finset.mem_union] at hz
    have hcenter {w : Fine} (hb : z ∈ Blk S.toDomSeq 0 w) : z = w := by
      have he := (Finset.mem_filter.mp hb).2
      change Blocks.cen S.L 0 z = w at he
      simpa only [cen_zero] using he
    exact hz.imp hcenter (fun hz' => by
      simpa only [ynext, pow_zero, Nat.cast_one, one_smul] using hcenter hz')
  have hn : 1 < SequenceAverages.N0 S := by
    rw [N0_eq]
    have hp := Nat.pow_pos S.Lpos (n := S.mT + S.k)
    omega
  have hdiff : x + unit _ μ ≠ x + unit _ ν := by
    intro he
    have hu := add_left_cancel he
    have hone : (1 : ZMod (SequenceAverages.N0 S)) = 0 := by
      simpa only [unit, Pi.single_eq_same, Pi.single_eq_of_ne hμν] using congrFun hu μ
    let _ : Fact (1 < SequenceAverages.N0 S) := ⟨hn⟩
    exact one_ne_zero hone
  rcases htwo h.1 with h₁ | h₁ <;>
    rcases htwo h.2.1 with h₂ | h₂ <;> rcases htwo h.2.2.1 with h₃ | h₃
  all_goals first
    | exact add_unit_ne hn x μ (h₂.trans h₁.symm)
    | exact add_unit_ne hn x ν (h₃.trans h₁.symm)
    | exact hdiff (h₂.trans h₃.symm)

omit [NeZero N] in
theorem support_row_chart_plaquettes {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : SupportedConfig S W N) {α : ℝ}
    (hP : SupportedChartPlaquettes S W U α) (c : LBond S)
    (μ ν : Fin 4) (x : Fine) (hμν : μ ≠ ν)
    (hx : PlaqIn ((S.ef ⁻¹' S.Ω (c.scale - 1)) ∩ Xc S c.scale (initialFine S c) c.val.2.2) μ ν x) :
    hs ((plaq (supportedConfigValue S W U) μ ν x : Mat) - 1) ≤
      α * (a0 S / sp S.L S.k (c.scale - 1)) ^ 2 := by
  have hc : c ∈ retainedLayerBonds S (S.ef '' W) := by
    by_cases hp : 0 < c.scale
    · exact support_positive_row S hW hRM c hp
    · exact False.elim (no_plaquette_at_scale_zero S c (by omega) μ ν x hμν
        ⟨hx.1.2, hx.2.1.2, hx.2.2.1.2, hx.2.2.2.2⟩)
  have hInside {y : Fine} (hy : y ∈ (S.ef ⁻¹' S.Ω (c.scale - 1)) ∩
      Xc S c.scale (initialFine S c) c.val.2.2) : y ∈ W ∩ S.ef ⁻¹' S.Ω (c.scale - 1) :=
    ⟨support_row_inside S hW hRM c hc hy.2, hy.1⟩
  exact hP _ ((Nat.sub_le _ _).trans c.property.1) μ ν x hμν
    ⟨hInside hx.1, hInside hx.2.1, hInside hx.2.2.1, hInside hx.2.2.2⟩

end

end CoreLean.RetainedVariational
