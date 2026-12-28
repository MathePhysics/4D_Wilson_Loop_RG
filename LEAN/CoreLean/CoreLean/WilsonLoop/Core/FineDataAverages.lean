module

public import CoreLean.WilsonLoop.Core.AxialAveragesCompare
public import CoreLean.WilsonLoop.Core.AxialStraightAverages
public import CoreLean.WilsonLoop.Core.AxialStraightData
public import CoreLean.WilsonLoop.Core.CentralBondClose
public import CoreLean.WilsonLoop.Core.CloseFieldAverages
public import CoreLean.WilsonLoop.Core.NestedMinimisers

/-!
# The coarse averages of a regular field with trivial data on finer layers

Let the averages of a gauge field `U` be `1` on the bonds of the layers of a sequence of domains in
a set `Y`, and let the plaquettes of `U` in `Y` be small in the unit of a scale `h`.  Then the
averages of `U` of the scales `i ≤ h` are near `1` also on the bonds of `T^{(i)}` in `Y` which lie
where the sequence has finer layers.  The chain needs this next to the surface `∂𝒲₂`, where the cut
sequence is finer than the sequence of the label: this is the comparison of the averages with the
trivial data in the proof of `prop:chain-regular` of the Core, in the paragraph "The configuration
`U_{1,2}` next to the surface".  The conclusion of that paragraph, `eq:cut-trivial`, which is a
bound of `U_{1,2}` itself in a gauge, is not stated here.

The proof is an induction over the scales.  A bond `c` of `T^{(i+1)}` with an end in `Ω_{i+1}` is a
bond of the layer.  Otherwise the blocks of its ends miss `Ω_{i+1}`, and `M(V)(c)`, `V = M^i(U)`, is
near the straight path of `L` bonds of `T^{(i)}` in these blocks, up to the size of the loops of
`c`, which the plaquettes of `V` bound.  With `d_i` for the bound at the scale `i` this gives
`d_{i+1} ≤ L d_i + C α L^{-2(h-i-1)}` and `d_0 = 0`, so that `d_i ≤ A α L^{-2(h-i)}`.

## Main statements

* `CoreLean.WilsonLoop.exists_norm_blockAverage_sub_one_le_of_avgLoopsAt`: the block average at a
  bond whose loops are within `e` of `1`, of a field within `δ` of `1`, is within `K e + L δ` of
  `1`.
* `CoreLean.WilsonLoop.exists_norm_stepAverage_sub_one_le`: the same for one step of the scales,
  with the bound of the loops by the plaquettes.
* `CoreLean.WilsonLoop.exists_norm_averages_sub_one_le_of_layerBonds`: the averages of a
  regular field with trivial data on finer layers.
* `CoreLean.WilsonLoop.exists_bondDeviation_averages_straightExt_le_of_bondDeviation_le`: the
  averages on a layer of a minimal configuration in the axial gauge whose data there are near a
  given field (`cor:axial-straight`).

## References

* Core, `def:average`, `lem:average-domain`(i), `prop:regular-averages`(ii), `prop:chain-regular`
  and its proof, `lem:third-link-identity`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField CoreLean.Average LatticePaths LatticeKappa BlockPaths AverageHolo

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The average at a bond with small loops, of a field near `1`** (Core, `def:average`): there is
a number `K`, depending on `G` and `r_G` only, such that for odd `L` and a bond `c` of the coarse
lattice, if the loops of `c` for `V` are within `e ≤ r_G` of `1` and `V` is within `δ` of `1` on the
bonds of the two blocks of `c`, then `‖M(V)(c) - 1‖ ≤ K e + L δ`.  The factor of `δ` is the length
of the straight path of `c`; the loops, which are longer, enter by `e`. -/
theorem exists_norm_blockAverage_sub_one_le_of_avgLoopsAt (hr : G.IsLogRadius r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {L : ℕ}, Odd L → ∀ {n : ℕ} [NeZero (L * n)], 2 ≤ n → ∀ (μ : Fin 4)
      (y : Site n) (V : GField G (L * n)) {e δ : ℝ}, 0 ≤ e → e ≤ r → V.toConfig.AvgLoopsAt e L μ y →
      (∀ b ∈ Form1.bondsIn (blockPair L μ y), ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1‖ ≤ δ) →
        ‖(((blockAverage G hr L V μ y : G.carrier) : GLN) : Mat) - 1‖ ≤ K * e + L * δ := by
  obtain ⟨K, hK⟩ := hr.exists_lipschitzOnWith_logM
  refine ⟨K, K.2, ?_⟩
  intro L hL n _ hn μ y V e δ he her hl hV
  have h1 (γ : List (Bond (L * n))) : (1 : GField G (L * n)).toConfig.hol γ = 1 :=
    Config.hol_one γ
  have h := norm_blockAverage_mul_inv_sub_one_le_of_avgLoopsAt (R := 1) (δ := δ) hr hK hL hn he
    (fun x Γ Γ' ↦ (hl x Γ Γ').trans her)
    (fun x Γ Γ' ↦ by simpa [Average.InBall, h1] using hr.pos.le)
    (fun x Γ Γ' ↦ by simpa [Average.InBall, h1] using hl x Γ Γ')
    (fun b hb ↦ by simpa using hV b hb)
  rw [blockAverage_one] at h
  simpa using h

variable [NeZero N]

/-- **One step of the averages at a field near `1`** (Core, `def:average`, `lem:average-domain`(i)):
there are `A ≥ 0` and `c > 0`, depending on `G` and `r_G` only, with the following property.  Let
the plaquettes of a gauge field `V` of `T^{(i)}` with corners in the two blocks of a bond `c` of
`T^{(i+1)}` be at most `β L⁻²`, `0 ≤ β ≤ c`, and let `V` be within `δ` of `1` on the bonds with both
ends in these blocks.  Then `‖M(V)(c) - 1‖ ≤ A β + L δ`. -/
theorem exists_norm_stepAverage_sub_one_le (hr : G.IsLogRadius r) :
    ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∀ {S : Scales} {i : ℕ} (hi : i + 1 ≤ S.k)
      (c' : Fin 4 × Site (S.cellNum (i + 1))) (V : GField G (S.cellNum i)) {β δ : ℝ},
      0 ≤ β → β ≤ c →
      (∀ p : Site (S.cellNum i) × Fin 4 × Fin 4,
        DomainSeq.plaqCornerSites i (by omega) p ⊆ S.bondCells hi c' →
          (plaqDev V p : ℝ) ≤ β * ((S.L : ℝ) ^ 2)⁻¹) →
      (∀ b ∈ S.bondsWithin i (by omega) (S.bondCells hi c'),
        ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1‖ ≤ δ) →
      ‖(((stepAverage S hr i hi V c'.1 c'.2 : G.carrier) : GLN) : Mat) - 1‖ ≤ A * β + S.L * δ := by
  obtain ⟨K, hK, H⟩ := exists_norm_blockAverage_sub_one_le_of_avgLoopsAt hr
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hr₀ := hr.pos
  refine ⟨K * (4 * Real.sqrt N), r / (4 * Real.sqrt N), by positivity, by positivity, ?_⟩
  intro S i hi c V β δ hβ hβc hP hV
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have e₀ : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * (β * ((S.L : ℝ) ^ 2)⁻¹)) = 4 * Real.sqrt N * β := by
    field_simp
  have hle : 4 * Real.sqrt N * β ≤ r := by
    rwa [le_div_iff₀ (by positivity), mul_comm] at hβc
  have e := (S.L_mul_cellNum_succ (j := i) (by omega)).symm
  have hcast : ∀ w : Site (S.L * S.cellNum (i + 1)),
      w.cast e.symm = fun σ ↦ ((w σ).val : ZMod (S.cellNum i)) :=
    fun w ↦ Site.cast_eq_natCast_val ..
  have hloops := S.avgLoopsAt_of_plaqDev_le hi (S.isUnion_bondCells hi c) le_rfl (V := V)
    (by positivity) e₀.le c.1 c.2 (S.centre_mem_bondCells_left hi c)
    (S.centre_mem_bondCells_right hi c) hP
  have key := H S.odd_L (S.two_le_cellNum _) c.1 c.2 (V.cast e) (by positivity) hle hloops
    (δ := δ) fun ⟨σ, w⟩ ⟨hw, hw'⟩ ↦ ?_
  · exact key.trans_eq (by ring)
  · rw [GField.cast_apply_eq]
    refine hV (σ, w.cast e.symm) (Scales.mem_bondsWithin.2 ⟨?_, ?_⟩)
    · rw [hcast]
      exact S.centre_natCast_val_mem_bondCells hi hw
    · have h' := S.centre_natCast_val_mem_bondCells hi hw'
      rwa [← hcast, Site.cast_add_unit] at h'

/-- **The averages of a regular field with trivial data on finer layers** (Core, the proof of
`prop:chain-regular`, "The configuration `U_{1,2}` next to the surface"): there are `A ≥ 1` and
`c > 0`, depending on `G` and `r_G` only, with the following property.  Let `Y` be a union of cells
of `T^{(h)}`, let the plaquettes of a gauge field `U` with corners in `Y` be at most `α (a₀/a_h)²`,
`0 ≤ α ≤ c`, and let the averages of `U` be `1` on the bonds in `Y` of the layers `j ≤ h` of a
sequence of domains.
Then for `i ≤ h` and every bond `b` of `T^{(i)}` with both ends in `Y` and no end in `Ω_{i+1}`,
`‖M^i(U)(b) - 1‖ ≤ A α L^{-2(h-i)}`.

A bond with an end in `Ω_i` is one of the layer, and there the average is `1`.  The others lie where
the sequence is finer than `T^{(i)}`.  The field `U` need not be in an axial gauge.  The statement
`eq:cut-trivial` on `U_{1,2}` itself, for which the Core uses this bound, is not stated. -/
theorem exists_norm_averages_sub_one_le_of_layerBonds (hr : G.IsLogRadius r) :
    ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧ ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      (D : DomainSeq S e he R) {h : ℕ} (hh : h ≤ S.k) {Y : Finset (Site S.size)},
      (S.cells h hh).IsUnion Y → ∀ {U : GField G S.size} {α : ℝ}, 0 ≤ α → α ≤ c →
      (∀ x ν ρ, plaqCorners x ν ρ ⊆ Y →
        (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing h) ^ 2) →
      (∀ j (hj : j ≤ S.k), j ≤ h → ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj Y →
        Data.averages hr U j b.1 b.2 = 1) →
      ∀ i (hi : i ≤ S.k), i ≤ h → ∀ b ∈ S.bondsWithin i hi Y,
        b ∉ S.bondsMeeting i hi (D.Ω (i + 1)) →
          ‖(((Data.averages hr U i b.1 b.2 : G.carrier) : GLN) : Mat) - 1‖ ≤
            A * α * (((S.L : ℝ) ^ 2)⁻¹) ^ (h - i) := by
  obtain ⟨A, c, hA, hc, H⟩ := exists_norm_stepAverage_sub_one_le (N := N) hr
  refine ⟨3 * A + 1, min (c / 2) (regAvgUniformConst G r), by linarith,
    lt_min (half_pos hc) (regAvgUniformConst_pos G hr.pos), ?_⟩
  intro S e he R D h hh Y hY U α hα hαc hU hdata i
  obtain ⟨hαc₁, hαc₂⟩ := le_min_iff.1 hαc
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  set q : ℝ := ((S.L : ℝ) ^ 2)⁻¹ with hq
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : q ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  -- a bond of the layer, and a bond with no end in `Ω_i`
  induction i with
  | zero =>
    intro hi hih b hb hbΩ
    have hbl : b ∈ D.layerBonds 0 hi := by
      rw [D.layerBonds_eq_sdiff, mem_sdiff]
      exact ⟨Scales.mem_bondsMeeting.2 (.inl (D.Ω_zero ▸ mem_univ _)), hbΩ⟩
    rw [hdata 0 hi hih b hbl hb]
    simp only [OneMemClass.coe_one, Units.val_one, sub_self, norm_zero]
    positivity
  | succ i ih =>
    intro hi hih b hb hbΩ
    by_cases hbi : b ∈ S.bondsMeeting (i + 1) hi (D.Ω (i + 1))
    · rw [hdata _ hi hih b (by rw [D.layerBonds_eq_sdiff, mem_sdiff]; exact ⟨hbi, hbΩ⟩) hb]
      simp only [OneMemClass.coe_one, Units.val_one, sub_self, norm_zero]
      positivity
    obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
    have hcells : S.bondCells hi b ⊆ Y :=
      S.bondCells_subset hi (hY.of_dvd (S.cells_side_dvd_cells hi hh hih)) hb₁ hb₂
    have hmiss (x) (hx : x ∈ S.bondCells hi b) : x ∉ D.Ω (i + 1) := fun hxΩ ↦ by
      have hc := ((D.isUnion_cells hi).centre_mem_iff _).2 (D.isUnion_cells hi x hxΩ)
      refine hbi (Scales.mem_bondsMeeting.2 ?_)
      rcases Scales.mem_bondCells.1 hx with h | h
      exacts [.inl (h ▸ hc), .inr (h ▸ hc)]
    have hstep := H hi b (Data.averages hr U i) (β := 2 * α * q ^ (h - (i + 1)))
      (δ := (3 * A + 1) * α * q ^ (h - i)) (by positivity) ?_ (fun p hp ↦ ?_) (fun b' hb' ↦ ?_)
    · rw [Data.averages_apply_of_le _ _ hi, fieldAverage_succ_eq_stepAverage]
      rw [Data.averages_apply_of_le _ _ (by omega)] at hstep
      have hqL : S.L * q ≤ 1 / 3 := by
        rw [hq, pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        exact (inv_anti₀ (by norm_num) hL).trans_eq (one_div 3).symm
      have hαq : 0 ≤ α * q ^ (h - (i + 1)) := by positivity
      have e : q ^ (h - i) = q ^ (h - (i + 1)) * q := by rw [← pow_succ]; congr 1; omega
      refine hstep.trans ?_
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hqL (mul_nonneg (by linarith : 0 ≤ 3 * A + 1) hαq)]
    · have := mul_le_of_le_one_right hα (pow_le_one₀ hq₀ hq₁ (n := h - (i + 1)))
      linarith
    · rw [Data.averages_apply_of_le _ _ (by omega)]
      refine (plaqDev_fieldAverage_le_two_mul_pow_of_le hr hh hY (by omega) hα hαc₂ hU p
        (hp.trans hcells)).trans_eq ?_
      rw [mul_assoc (2 * α), ← hq, ← pow_succ]
      congr 2
      omega
    · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb'
      exact ih (by omega) (by omega) b' (Scales.bondsWithin_mono hcells hb') fun h' ↦
        (Scales.mem_bondsMeeting.1 h').elim (hmiss _ h₁) (hmiss _ h₂)

/-- **`cor:axial-straight` on a layer, for data near a given field** (Core, the proofs of
`lem:localised-background` and of `prop:chain-regular`, "The fields"): there are `C_s ≥ 1` and
`c_s > 0`, depending on `G` and `r_G` only, with the following property.  Let `F` be a continuation
of the minimal configuration, in the axial gauge for the mean transports, of a sequence of domains
on `W` for data `V` which are regular with a constant `0 ≤ a ≤ a^v_1`, `B₃a ≤ c_s`.  Let
`Y ⊆ W ∩ (Ω_j \ Ω_{j+1})` be a union of cells of `T^{(j)}`, and let the data `V` be within `δ` of a
field `A` on the bonds of `T^{(j)}` with both ends in `Y`.  Then for `i ≤ j` the averages of the
order `i` of `F` are within `C_s B₃a + δ` of those of the straight extension `Q^{s*}_j A`, on the
bonds of `T^{(i)}` with both ends in `Y`. -/
theorem exists_bondDeviation_averages_straightExt_le_of_bondDeviation_le
    (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ},
      D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃ → ∀ {V : Data G S} {a δ : ℝ}, 0 ≤ a → a ≤ a₁v →
      0 ≤ B₃ → B₃ * a ≤ cs → 0 ≤ δ → IsRegularData hr D W V a → ∀ {F : GField G S.size},
      restrict W F = axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V →
      ∀ {j : ℕ} (hj : j ≤ S.k) {Y : Finset (Site S.size)}, (S.cells j hj).IsUnion Y →
      Y ⊆ W ∩ (D.Ω j \ D.Ω (j + 1)) → ∀ {A : GField G (S.cellNum j)},
      (∀ b ∈ S.bondsWithin j hj Y, bondDeviation (V j) A b ≤ ENNReal.ofReal δ) →
      ∀ {i : ℕ} (hi : i ≤ S.k), i ≤ j → ∀ b ∈ S.bondsWithin i hi Y,
        bondDeviation (Data.averages hr F i) (Data.averages hr (straightExt S j hj A) i) b ≤
          ENNReal.ofReal (Cs * (B₃ * a) + δ) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro S e he R _ D W a₀v a₁v B₃ HD V a δ ha haa hB₃ hac hδ hV F hF j hj Y hY hYW A hA i hi hij b
    hb
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  have hbW : S.bondCells hi b ⊆ W := (S.bondCells_subset hi
    (hY.of_dvd (Scales.cells_side_dvd_cells hi hj hij)) h₁ h₂).trans
      (hYW.trans inter_subset_left)
  rw [bondDeviation_congr (Data.averages_apply_congr_of_restrict_eq
      (hF.trans (restrict_extend V.background _).symm) hi hbW) rfl,
    ENNReal.ofReal_add (mul_nonneg (by linarith) (mul_nonneg hB₃ ha)) hδ,
    Data.averages_apply_of_le _ _ hi, Data.averages_apply_of_le _ _ hi]
  refine (bondDeviation_le_add _ (fieldAverage S hr i hi (straightExt S j hj (V j))) _ _).trans
    (add_le_add (H .mean D HD.containsΩOneBonds.Ω_one_subset (mul_nonneg hB₃ ha) hac _
      (HD.axialMinimiser_mem_constraintSet _ ha haa hV) (HD.isAxialGaugeOn_axialMinimiser _
        (hV.mono haa)) hj (fun _ _ _ _ ↦ rfl) hij b (hYW h₁) (hYW h₂)) ?_)
  exact bondDeviation_fieldAverage_straightExt_le hr hij hj hY (fun c hc ↦ hA c <|
    Scales.mem_bondsWithin.2 <| (mem_bondsIn.1 hc).imp CubeGrid.mem_pointsIn.1
      CubeGrid.mem_pointsIn.1) h₁ h₂

end CoreLean.WilsonLoop
