module

public import CoreLean.WilsonLoop.Core.MinimiserSplit
public import CoreLean.WilsonLoop.Core.BoundaryDefined
public import CoreLean.WilsonLoop.Core.BoundaryChangeTests
public import CoreLean.WilsonLoop.Core.ActivitySumGeometry
public import CoreLean.WilsonLoop.Core.LayerDeviation

@[expose] public section

/-! # The boundary fields of two configurations with the same averages

Core, the remark before `prop:boundary-potentials` (l. 14425): "the two labels have the same fields on the sets `𝖸` of these steps, ..., so that the local
minimisers `U_𝖸` of the two backgrounds are those of the label". Two configurations in the axial gauge whose averages agree on the bonds of the layers of the
label in a set `A` have the same local minimisers on the parts of the sets `𝖸` in `A`, if `A` divides the region of the large fields into two separated
parts (`FINDINGS.md`, F631). At a step of the formation the new domain leaves `A`, at an operation the treated components do.

* `Label.step_localisedField_congr`: one step, at two pairs of fields.
* `Label.step_localisedField_eq`: one step, at the averages of two configurations.
* `Label.Formation.localFields`: the values of the local minimisers along the formation.
* `Label.Formation.boundaryFields_eq_of_isAxialGauge`: the boundary fields in the axial gauge.
* `Label.Formation.localFields_eq`: the comparison along the formation. -/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The axial gauge of a sequence with larger domains contains that of the sequence. -/
theorem DomainSeq.IsAxialGauge.mono {r : ℝ} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R}
    {D' : DomainSeq S e' he' R'} {𝔱 : TransportRule G S} {hr : G.IsLogRadius r} (h : ∀ i, D.Ω i ⊆ D'.Ω i) {F : GField G S.size}
    (hF : D'.IsAxialGauge 𝔱 hr F) : D.IsAxialGauge 𝔱 hr F := fun x n hn => hF x n (hn.trans_le (by
  by_contra hlt
  exact (mem_sdiff.1 (D'.mem_sdiff_sc x)).2 (D'.Ω_anti (by omega) (h _ (mem_sdiff.1 (D.mem_sdiff_sc x)).1))))

namespace Label

variable {C : CubeSystem} {P : BoundaryParams C G}

/-- The averages of two straight extensions agree at a bond if the fields agree at the bond of the cells of its ends, where these differ. -/
theorem fieldAverage_straightExt_congr {S : Scales} {r : ℝ} {hr : G.IsLogRadius r} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.k) {V V' : GField G (S.cellNum j)} (μ : Fin 4) (y : Site (S.cellNum i))
    (h : CubeGrid.parent (S.cells i (hij.trans hj)) (S.cells j hj) (y + unit _ μ : Site (S.cellNum i)) =
      (CubeGrid.parent (S.cells i (hij.trans hj)) (S.cells j hj) y + unit _ μ : Site (S.cellNum j)) →
      V μ (CubeGrid.parent (S.cells i (hij.trans hj)) (S.cells j hj) y) = V' μ (CubeGrid.parent (S.cells i (hij.trans hj)) (S.cells j hj) y)) :
    fieldAverage S hr i (hij.trans hj) (straightExt S j hj V) μ y =
      fieldAverage S hr i (hij.trans hj) (straightExt S j hj V') μ y := by
  rw [(fieldAverage_straightExt S hr hij hj V).1, (fieldAverage_straightExt S hr hij hj V').1]
  unfold gridExt
  by_cases hp : (S.cellsOn hij hj).cubeOf y = (S.cellsOn hij hj).cubeOf (y + unit _ μ)
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp, S.cubeOf_cellsOn_eq_parent hij hj y]
    rw [S.cubeOf_cellsOn_eq_parent hij hj y, S.cubeOf_cellsOn_eq_parent hij hj _] at hp
    exact h ((CubeGrid.parent_add_unit (Scales.cells_side_dvd_cells _ hj hij) y μ).resolve_left fun h1 => hp h1.symm)

section Step

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}

theorem isUnion_boundaryRegion_cells (P : BoundaryParams C G) : (C.cells (n + 1) hk).IsUnion ((ℓ.step σ hLR).boundaryRegion n) := by
  have hdvd : ∀ j (hj : j ≤ n + 1) (_ : n ≤ j), (C.cells (n + 1) hk).side ∣ (C.pi j (hj.trans hk)).side := fun j hj hn => by
    rw [C.cells_side (n + 1) hk]
    exact (pow_dvd_pow C.L (by have := P.eMc_add_two_le; omega : n + 1 ≤ C.eM + j)).trans (by rw [C.pi_side, CubeSystem.M, ← pow_add])
  rw [boundaryRegion_step_eq_outerRegion_sdiff]
  refine ((ℓ.step σ hLR).isUnion_outerRegion n.le_succ (hdvd n n.le_succ le_rfl) fun h0 h1 => ?_).sdiff
    (((ℓ.step σ hLR).isUnion_Λ (n + 1) le_rfl).of_dvd (hdvd (n + 1) le_rfl n.le_succ))
  subst h0
  exact (hdvd 1 le_rfl (Nat.zero_le _)).trans (C.pi_side_dvd_r h1)

/-- **The local minimisers of a step at two pairs of fields agree on the part of `𝖸` in `A`**, if the fields agree on the bonds of the layers `n + 1` and `n`
in `A`, and `A` divides the region of the large fields into two parts at a distance greater than `3 a_{n+1}`. -/
theorem step_localisedField_congr [NeZero N] (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hWL : ((ℓ.step σ hLR).boundarySeq P n hk).ContainsLayerBlocks ((ℓ.step σ hLR).boundaryRegion n))
    (hW : ((ℓ.step σ hLR).boundarySeq P n hk).ContainsΩOneBonds ((ℓ.step σ hLR).boundaryRegion n)) {B₃ : ℝ}
    (hM : MinimalOrbit P.hr ((ℓ.step σ hLR).boundarySeq P n hk) ((ℓ.step σ hLR).boundaryRegion n) P.hG P.a₀v P.a₁v B₃)
    (ha₁ : 0 ≤ P.a₁v) (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r C.L) {V₁ V₁' : GField G (C.cellNum (n + 1))} {V₀ V₀' : GField G (C.cellNum n)}
    (hV : IsRegularData P.hr ((ℓ.step σ hLR).boundarySeq P n hk) ((ℓ.step σ hLR).boundaryRegion n) ((ℓ.step σ hLR).toDomainSeq.boundaryData P.toBoundaryNumbers n hk V₁ V₀) P.a₁v)
    (hV' : IsRegularData P.hr ((ℓ.step σ hLR).boundarySeq P n hk) ((ℓ.step σ hLR).boundaryRegion n) ((ℓ.step σ hLR).toDomainSeq.boundaryData P.toBoundaryNumbers n hk V₁' V₀') P.a₁v)
    {A : Finset (Site C.size)}
    (hsep : ∀ x y, x ∉ (ℓ.step σ hLR).Λ (n + 1) → y ∉ (ℓ.step σ hLR).Λ (n + 1) → Blocks.dinf x y ≤ 3 * C.L ^ (n + 1) → x ∈ A → y ∈ A)
    (hF₁ : ∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds (n + 1) hk, (C.cells (n + 1) hk).centre b.2 ∈ A →
      (C.cells (n + 1) hk).centre (b.2 + unit _ b.1) ∈ A → V₁ b.1 b.2 = V₁' b.1 b.2)
    (hF₀ : ∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds n hk.le, (C.cells n hk.le).centre b.2 ∈ A →
      (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ A → V₀ b.1 b.2 = V₀' b.1 b.2)
    {b : Fin 4 × Site (C.cellNum n)} (hb : (C.cells n hk.le).centre b.2 ∈ (ℓ.step σ hLR).boundaryRegion n)
    (hb' : (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ hLR).boundaryRegion n) (hbA : (C.cells n hk.le).centre b.2 ∈ A) :
    (ℓ.step σ hLR).toDomainSeq.localisedField P.toBoundaryNumbers ((ℓ.step σ hLR).boundaryRegion n) n hk
        V₁ V₀ b.1 b.2 =
      (ℓ.step σ hLR).toDomainSeq.localisedField P.toBoundaryNumbers ((ℓ.step σ hLR).boundaryRegion n) n hk
        V₁' V₀' b.1 b.2 := by
  set T := ℓ.step σ hLR with hT
  set Y := T.boundaryRegion n with hY
  set D := T.boundarySeq P n hk with hD
  have hYc : (C.cells (n + 1) hk).IsUnion Y := isUnion_boundaryRegion_cells P
  have hYΛ : ∀ {x}, x ∈ Y → x ∉ T.Λ (n + 1) := fun hx => (mem_boundaryRegion.1 hx).2
  have hpow : ∀ {i}, i ≤ n + 1 → C.L ^ i ≤ C.L ^ (n + 1) := fun hi => Nat.pow_le_pow_right C.L_pos hi
  have hpos : 0 < C.L ^ (n + 1) := pow_pos C.L_pos _
  have hAA : ∀ {x y}, x ∈ Y → y ∈ Y → Blocks.dinf x y ≤ 3 * C.L ^ (n + 1) → (x ∈ A ↔ y ∈ A) := fun hx hy h =>
    ⟨hsep _ _ (hYΛ hx) (hYΛ hy) h, hsep _ _ (hYΛ hy) (hYΛ hx) ((Blocks.dinf_comm _ _).trans_le h)⟩
  have hside : ∀ i (hi : i ≤ C.k), (C.cells i hi).side = C.L ^ i := fun i hi => C.cells_side i hi
  have hle : ∀ {i} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}, b ∈ D.layerBonds i hi → i ≤ n + 1 := fun {i} hi b hb => by
    by_contra h
    have h1 := (D.mem_layerBonds.1 hb).1
    rw [hD, boundarySeq_Ω_of_lt (by omega)] at h1
    simp at h1
  have hΩ1 : D.Ω 1 ⊆ Y := by
    rw [hD, boundarySeq_Ω, minimalΩ_of_le (by omega)]
    exact inter_subset_right.trans (minimalDomain_subset le_rfl)
  have hbc : ∀ {i} (hi : i ≤ C.k) (_ : i ≤ n + 1) {b : Fin 4 × Site (C.cellNum i)} {x y : Site C.size}, x ∈ C.toScales.bondCells hi b →
      y ∈ C.toScales.bondCells hi b → Blocks.dinf x y ≤ 3 * C.L ^ (n + 1) := fun {i} hi hin b x y hx hy => by
    have h1 : ∀ z ∈ C.toScales.bondCells hi b, Blocks.dinf ((C.cells i hi).centre b.2) z ≤ C.L ^ i + C.L ^ i := fun z hz => by
      have h2 := (C.cells i hi).dinf_lt_of_near (r := 0) (x := (C.cells i hi).centre ((C.cells i hi).cubeOf z)) (y := z) (by
        rw [CubeGrid.cubeOf_centre]; exact Cubes.near_refl 0 _)
      rw [zero_add, one_mul, hside i hi] at h2
      rcases Scales.mem_bondCells.1 hz with h3 | h3
      · rw [h3] at h2; omega
      · rw [h3] at h2
        have h4 := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
        rw [hside i hi] at h4
        exact (Blocks.dinf_triangle _ _ _).trans (Nat.add_le_add h4 h2.le)
    have h2 : ∀ z ∈ C.toScales.bondCells hi b, ∀ z' ∈ C.toScales.bondCells hi b, (C.cells i hi).cubeOf z = b.2 → Blocks.dinf z z' ≤ 3 * C.L ^ i :=
      fun z hz z' hz' hzb => by
        have h3 := (C.cells i hi).dinf_lt_of_near (r := 0) (x := z) (y := (C.cells i hi).centre b.2) (by
          rw [CubeGrid.cubeOf_centre (g := C.cells i hi) b.2, hzb]; exact Cubes.near_refl 0 _)
        rw [zero_add, one_mul, hside i hi] at h3
        have h4 := h1 z' hz'
        have h5 := Blocks.dinf_triangle z ((C.cells i hi).centre b.2) z'
        omega
    have h3 := Nat.mul_le_mul_left 3 (hpow hin)
    rcases Scales.mem_bondCells.1 hx with hx' | hx'
    · exact (h2 x hx y hy hx').trans h3
    rcases Scales.mem_bondCells.1 hy with hy' | hy'
    · exact (Blocks.dinf_comm _ _).trans_le ((h2 y hy x hx hy').trans h3)
    · have h4 := (C.cells i hi).dinf_lt_of_near (r := 0) (x := x) (y := y) (by rw [hx', hy']; exact Cubes.near_refl 0 _)
      rw [zero_add, one_mul, hside i hi] at h4
      have h5 := hpow hin
      omega
  -- the splitting of the problem
  have hspl : D.Splits Y Aᶜ := by
    have hAc : ∀ {x y}, x ∈ Y → y ∈ Y → Blocks.dinf x y ≤ 3 * C.L ^ (n + 1) → (x ∈ Aᶜ ↔ y ∈ Aᶜ) := fun hx hy h => by
      rw [mem_compl, mem_compl, hAA hx hy h]
    refine ⟨fun x hx y hy h => hAc hx hy (h.trans (by omega)), fun i hi b hb h1 h2 x hx y hy => ?_, fun m hm x hx y hxy => ?_⟩
    · exact hAc (hWL i hi b hb h1 h2 hx) (hWL i hi b hb h1 h2 hy) (hbc hi (hle hi hb) hx hy)
    · have hm1 : m + 1 ≤ n + 1 := by
        by_contra h
        rw [hD, boundarySeq_Ω_of_lt (by omega)] at hx
        simp at hx
      have hy : y ∈ D.Ω (m + 1) := D.isUnion_cells hm x hx (CubeGrid.mem_sites.2 hxy)
      have h1 : D.Ω (m + 1) ⊆ Y := (D.Ω_anti (by omega)).trans hΩ1
      refine hAc (h1 hy) (h1 hx) ?_
      have h2 := (C.cells (m + 1) hm).dinf_lt_of_near (r := 0) (x := y) (y := x) (by rw [hxy]; exact Cubes.near_refl 0 _)
      rw [zero_add, one_mul, hside _ hm] at h2
      have h3 := hpow hm1
      omega
  -- the data in `A`
  have hdata : ∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi, (C.cells i hi).centre b.2 ∈ Y → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ Y →
      (C.cells i hi).centre b.2 ∉ Aᶜ → T.toDomainSeq.boundaryData P.toBoundaryNumbers n hk V₁ V₀ i b.1 b.2 =
        T.toDomainSeq.boundaryData P.toBoundaryNumbers n hk V₁' V₀' i b.1 b.2 := by
    rintro i hi ⟨μ, y⟩ hb h1 h2 hA
    have hin := hle hi hb
    have hA1 : (C.cells i hi).centre y ∈ A := not_not.1 fun h => hA (mem_compl.2 h)
    have hA2 : (C.cells i hi).centre (y + unit _ μ) ∈ A := (hAA h1 h2 (((C.cells i hi).dinf_centre_add_unit_le y μ).trans (by
      rw [hside i hi]; have := hpow hin; omega))).1 hA1
    -- the centre of the cell of a site of `𝖸`
    have hcen : ∀ {j} (hij : i ≤ j) (hj : j ≤ C.k) (_ : j ≤ n + 1) (w : Site (C.cellNum i)), (C.cells i hi).centre w ∈ Y → (C.cells i hi).centre w ∈ A →
        (C.cells j hj).centre (CubeGrid.parent (C.cells i hi) (C.cells j hj) w) ∈ Y ∧ (C.cells j hj).centre (CubeGrid.parent (C.cells i hi) (C.cells j hj) w) ∈ A :=
      fun {j} hij hj hjn w hw hwA => by
        have h3 : (C.cells j hj).cubeOf ((C.cells i hi).centre w) = CubeGrid.parent (C.cells i hi) (C.cells j hj) w :=
          CubeGrid.mem_sites.1 (CubeGrid.centre_mem_sites_parent (Scales.cells_side_dvd_cells _ hj hij) w)
        have h4 : (C.cells j hj).centre (CubeGrid.parent (C.cells i hi) (C.cells j hj) w) ∈ Y :=
          hYc.of_dvd (Scales.cells_side_dvd_cells hj hk hjn) _ hw (CubeGrid.mem_sites.2 (by rw [CubeGrid.cubeOf_centre, h3]))
        have h5 := (C.cells j hj).dinf_lt_of_near (r := 0) (x := (C.cells i hi).centre w)
          (y := (C.cells j hj).centre (CubeGrid.parent (C.cells i hi) (C.cells j hj) w)) (by
            rw [CubeGrid.cubeOf_centre, h3]; exact Cubes.near_refl 0 _)
        rw [zero_add, one_mul, hside j hj] at h5
        have h6 := hpow hjn
        exact ⟨h4, (hAA hw h4 (by omega)).1 hwA⟩
    -- a union of cells contains the centre of the cell with the site
    have hmem : ∀ {j} (hij : i ≤ j) (hj : j ≤ C.k) (w : Site (C.cellNum i)) {X : Finset (Site C.size)}, (C.cells j hj).IsUnion X →
        ((C.cells i hi).centre w ∈ X ↔ (C.cells j hj).centre (CubeGrid.parent (C.cells i hi) (C.cells j hj) w) ∈ X) := fun {j} hij hj w X hX => by
      have h3 : (C.cells j hj).cubeOf ((C.cells i hi).centre w) = CubeGrid.parent (C.cells i hi) (C.cells j hj) w :=
        CubeGrid.mem_sites.1 (CubeGrid.centre_mem_sites_parent (Scales.cells_side_dvd_cells _ hj hij) w)
      exact ⟨fun h => hX _ h (CubeGrid.mem_sites.2 (by rw [CubeGrid.cubeOf_centre, h3])), fun h => hX _ h (CubeGrid.mem_sites.2 (by rw [CubeGrid.cubeOf_centre, h3]))⟩
    have hΩ2 : ∀ {j} {x : Site C.size}, n + 1 < j → x ∉ T.toDomainSeq.Ω j := fun hj hx => by
      have h3 : T.toDomainSeq.Ω _ = ∅ := T.Ω_of_lt _ hj
      rw [h3] at hx
      exact notMem_empty _ hx
    have hΩu : (C.cells (n + 1) hk).IsUnion (T.Ω (n + 1)) := T.toDomainSeq.isUnion_cells hk
    by_cases hbΩ : (μ, y) ∈ C.toScales.bondsMeeting i hi (T.Ω (n + 1))
    · refine (mixedData_of_mem hi hbΩ).trans (Eq.trans ?_ (mixedData_of_mem hi hbΩ).symm)
      refine fieldAverage_straightExt_congr hin hk μ y fun hp => ?_
      have h3 := hcen hin hk le_rfl y h1 hA1
      have h4 := hcen hin hk le_rfl (y + unit (C.cellNum i) μ) h2 hA2
      rw [hp] at h4
      refine hF₁ (μ, _) (T.toDomainSeq.mem_layerBonds.2 ⟨?_, hΩ2 (by omega), hΩ2 (by omega)⟩) h3.2 h4.2
      rcases Scales.mem_bondsMeeting.1 hbΩ with h | h
      · exact Or.inl ((hmem hin hk y hΩu).1 h)
      · have h5 := (hmem hin hk (y + unit (C.cellNum i) μ) hΩu).1 h
        rw [hp] at h5
        exact Or.inr h5
    · have hout := not_or.1 fun h => hbΩ (Scales.mem_bondsMeeting.2 h)
      have hin' : i ≤ n := by
        rcases Nat.lt_or_ge i (n + 1) with h | h
        · omega
        obtain rfl : i = n + 1 := le_antisymm hin h
        rcases (D.mem_layerBonds.1 hb).1 with h | h
        · exact absurd (boundarySeq_Ω_subset _ h) hout.1
        · exact absurd (boundarySeq_Ω_subset _ h) hout.2
      refine (mixedData_of_notMem hi hbΩ).trans (Eq.trans ?_ (mixedData_of_notMem hi hbΩ).symm)
      refine fieldAverage_straightExt_congr hin' hk.le μ y fun hp => ?_
      have h3 := hcen hin' hk.le n.le_succ y h1 hA1
      have h4 := hcen hin' hk.le n.le_succ (y + unit (C.cellNum i) μ) h2 hA2
      have hΩn : (C.cells n hk.le).IsUnion (T.Ω (n + 1)) := T.toDomainSeq.isUnion_cells_succ hk.le
      have h5 := mt (hmem hin' hk.le y hΩn).2 hout.1
      have h6 := mt (hmem hin' hk.le (y + unit (C.cellNum i) μ) hΩn).2 hout.2
      rw [hp] at h4 h6
      exact hF₀ (μ, _) (T.toDomainSeq.mem_layerBonds.2 ⟨Or.inl (T.Λ_subset_Ω n (T.boundaryRegion_subset n h3.1)), h5, h6⟩) h3.2 h4.2
  have hbcY := C.toScales.bondCells_subset hk.le (hYc.of_dvd (Scales.cells_side_dvd_cells hk.le hk n.le_succ)) hb hb'
  unfold DomainSeq.localisedField
  rw [DomainSeq.localisedMinimiser_eq_axialMinimiser hRM hWL hW hM ha₁ ha₀ hc, DomainSeq.localisedMinimiser_eq_axialMinimiser hRM hWL hW hM ha₁ ha₀ hc]
  refine fieldAverage_apply_congr_of_bondCells C.toScales P.hr hk.le b fun μ x hx hx' => ?_
  have hm := (mem_bondsIn (b := (μ, x))).2 ⟨hbcY hx, hbcY hx'⟩
  rw [SupportField.extend_of_mem _ _ hm, SupportField.extend_of_mem _ _ hm]
  exact hspl.axialMinimiser_eq hRM hWL hW hΩ1 hM ha₁ hV hV' hdata ⟨_, hm⟩ fun h => mem_compl.1 h
    ((hAA hb (hbcY hx) (hbc hk.le n.le_succ (C.toScales.centre_mem_bondCells_left hk.le b) hx)).1 hbA)

/-- **The local minimisers of a step at two configurations agree on the part of `𝖸` in `A`**, if the averages of the configurations agree on the bonds of the
layers in `A`, and `A` divides the region of the large fields into two parts at a distance greater than `3 a_{n+1}`. -/
theorem step_localisedField_eq [NeZero N] (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hWL : ((ℓ.step σ hLR).boundarySeq P n hk).ContainsLayerBlocks ((ℓ.step σ hLR).boundaryRegion n))
    (hW : ((ℓ.step σ hLR).boundarySeq P n hk).ContainsΩOneBonds ((ℓ.step σ hLR).boundaryRegion n)) {B₃ : ℝ}
    (hM : MinimalOrbit P.hr ((ℓ.step σ hLR).boundarySeq P n hk) ((ℓ.step σ hLR).boundaryRegion n) P.hG P.a₀v P.a₁v B₃)
    (ha₁ : 0 ≤ P.a₁v) (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r C.L) {F F' : GField G C.size}
    (hV : IsRegularData P.hr ((ℓ.step σ hLR).boundarySeq P n hk) ((ℓ.step σ hLR).boundaryRegion n) ((ℓ.step σ hLR).boundaryData P n hk F) P.a₁v)
    (hV' : IsRegularData P.hr ((ℓ.step σ hLR).boundarySeq P n hk) ((ℓ.step σ hLR).boundaryRegion n) ((ℓ.step σ hLR).boundaryData P n hk F') P.a₁v)
    {A : Finset (Site C.size)}
    (hsep : ∀ x y, x ∉ (ℓ.step σ hLR).Λ (n + 1) → y ∉ (ℓ.step σ hLR).Λ (n + 1) → Blocks.dinf x y ≤ 3 * C.L ^ (n + 1) → x ∈ A → y ∈ A)
    (hF : ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds j hj, (C.cells j hj).centre b.2 ∈ A →
      (C.cells j hj).centre (b.2 + unit _ b.1) ∈ A → fieldAverage C.toScales P.hr j hj F b.1 b.2 = fieldAverage C.toScales P.hr j hj F' b.1 b.2)
    {b : Fin 4 × Site (C.cellNum n)} (hb : (C.cells n hk.le).centre b.2 ∈ (ℓ.step σ hLR).boundaryRegion n)
    (hb' : (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ hLR).boundaryRegion n) (hbA : (C.cells n hk.le).centre b.2 ∈ A) :
    (ℓ.step σ hLR).toDomainSeq.localisedField P.toBoundaryNumbers ((ℓ.step σ hLR).boundaryRegion n) n hk
        (fieldAverage C.toScales P.hr (n + 1) hk F) (fieldAverage C.toScales P.hr n hk.le F) b.1 b.2 =
      (ℓ.step σ hLR).toDomainSeq.localisedField P.toBoundaryNumbers ((ℓ.step σ hLR).boundaryRegion n) n hk
        (fieldAverage C.toScales P.hr (n + 1) hk F') (fieldAverage C.toScales P.hr n hk.le F') b.1 b.2 :=
  step_localisedField_congr hRM hWL hW hM ha₁ ha₀ hc hV hV' hsep (hF (n + 1) hk) (hF n hk.le) hb hb' hbA

/-- The ends of a bond of `𝖲` lie in `𝖸`. -/
theorem centre_mem_boundaryRegion_of_mem_boundaryBonds (hM : (C.L + 9) * C.M₂ ≤ C.M) {b : Fin 4 × Site (C.cellNum n)}
    (hb : C.fineBond n hk.le b ∈ (ℓ.step σ hLR).boundaryBonds (n + 1)) :
    (C.cells n hk.le).centre b.2 ∈ (ℓ.step σ hLR).boundaryRegion n ∧ (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ hLR).boundaryRegion n := by
  rw [boundaryBonds_of_one_le _ (Nat.succ_pos n) hk] at hb
  obtain ⟨b', hb', he⟩ := hb.2
  rw [C.fineBond_injective n hk.le he] at hb'
  have hstep : Blocks.dinf ((C.cells n hk.le).centre b.2) ((C.cells n hk.le).centre (b.2 + unit _ b.1)) ≤ C.L ^ n :=
    ((C.cells n hk.le).dinf_centre_add_unit_le b.2 b.1).trans_eq (C.cells_side n hk.le)
  have hLn : C.L ^ n ≤ C.L ^ (n + 1) := Nat.pow_le_pow_right C.L_pos n.le_succ
  have hpos : 0 < C.L ^ (n + 1) := pow_pos C.L_pos _
  have hnum : 4 * (C.m (n + 1) hk).side < (C.r (n + 1) hk).side := by
    rw [C.r_side (j := n + 1) hk, C.m_side (j := n + 1) hk]
    have h2 : 0 < C.M₂ * C.R (n + 1) * C.L ^ (n + 1) := Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) hpos
    have h3 := Nat.mul_le_mul_right (C.R (n + 1) * C.L ^ (n + 1)) ((Nat.mul_le_mul_right C.M₂ (by omega : 9 ≤ C.L + 9)).trans hM)
    have e1 : 9 * C.M₂ * (C.R (n + 1) * C.L ^ (n + 1)) = 9 * (C.M₂ * C.R (n + 1) * C.L ^ (n + 1)) := by ring
    have e2 : C.M * (C.R (n + 1) * C.L ^ (n + 1)) = C.M * C.R (n + 1) * C.L ^ (n + 1) := by ring
    omega
  have hms : C.L ^ (n + 1) ≤ (C.m (n + 1) hk).side := by
    rw [C.m_side (j := n + 1) hk]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
  have hin : ∀ q q', q' ∈ (ℓ.step σ hLR).enlargedS (n + 1) hk → Blocks.dinf q' q ≤ C.L ^ n → q ∈ (ℓ.step σ hLR).boundaryRegion n := fun q q' hq' hqq => by
    by_contra h
    have h1 := side_le_dinf_add_of_mem_enlargedS σ hLR hq' h
    omega
  have h0 : ∀ q : Site C.size, Blocks.dinf q q ≤ C.L ^ n := fun q => by rw [Blocks.dinf_self]; exact Nat.zero_le _
  rcases Scales.mem_bondsMeeting.1 hb' with h | h
  · exact ⟨hin _ _ h (h0 _), hin _ _ h hstep⟩
  · exact ⟨hin _ _ h ((Blocks.dinf_comm _ _).trans_le hstep), hin _ _ h (h0 _)⟩

end Step

namespace Formation

/-- The bonds of the boundary fields start in the region of the large fields. -/
theorem notMem_Λ_of_mem_boundaryBonds (hM : (C.L + 9) * C.M₂ ≤ C.M) {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {i : ℕ} {b : Fin 4 × Site C.size}
    (hb : b ∈ f.boundaryBonds i) : b.2 ∉ ℓ.Λ n := by
  induction f with
  | zero => exact absurd hb (Set.notMem_empty _)
  | @step n ℓ f hk σ hLR ih =>
    by_cases hi : i = n + 1
    · subst hi
      rw [boundaryBonds_step_self] at hb
      have h1 := hb
      rw [boundaryBonds_of_one_le _ (Nat.succ_pos n) hk] at h1
      obtain ⟨b', -, rfl⟩ := h1.2
      exact (mem_boundaryRegion.1 (centre_mem_boundaryRegion_of_mem_boundaryBonds hM hb).1).2
    · rw [boundaryBonds_step_of_ne f hk σ hLR hi] at hb
      refine fun h => ih hb ?_
      have h1 := (ℓ.step σ hLR).Λ_anti n.le_succ h
      rwa [step_Λ_of_ne σ hLR (by omega)] at h1
  | operation f ρ hLR ih =>
    rw [rLabel_Λ_self, mem_union, not_or]
    exact ⟨ih hb.1, fun h => hb.2 (ρ.firstRegion_subset_region h)⟩

variable (P) in
/-- **The values `V^{(i-1)}_𝖸` of the local minimisers of the steps of a formation** at a configuration, at the records of the bonds of `T^{(i-1)}`. -/
def localFields : {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → GField G C.size → ℕ → Fin 4 → Site C.size → G.carrier
  | _, _, .zero, _ => 1
  | _, _, @Formation.step _ n ℓ f hk σ hLR, F => Function.update (localFields f F) (n + 1) fun μ x =>
      (ℓ.step σ hLR).toDomainSeq.localisedField P.toBoundaryNumbers ((ℓ.step σ hLR).boundaryRegion n) n hk
        (fieldAverage C.toScales P.hr (n + 1) hk F) (fieldAverage C.toScales P.hr n (Nat.le_of_succ_le hk) F) μ
          ((C.cells n (Nat.le_of_succ_le hk)).cubeOf x)
  | _, _, .operation f _ _, F => localFields f F

/-- **The boundary fields of a configuration in the axial gauge**: the transports are trivial, and the boundary field at a bond `b` of `𝖲_i` is
`(1/i) log(M^{i-1}(𝐔)(b) V^{(i-1)}_𝖸(b)⁻¹)`. -/
theorem boundaryFields_eq_of_isAxialGauge {F : GField G C.size} {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation)
    (hax : ℓ.toDomainSeq.IsAxialGauge P.𝔱 P.hr F) {i : ℕ} {μ : Fin 4} {x : Site C.size} (hx : (μ, x) ∈ f.boundaryBonds i) :
    ∃ m, ∃ hm : m + 1 ≤ C.k, i = m + 1 ∧ x = (C.cells m (Nat.le_of_succ_le hm)).centre ((C.cells m (Nat.le_of_succ_le hm)).cubeOf x) ∧
      f.boundaryFields P F i μ x = boundaryValue 1 1 (fieldAverage C.toScales P.hr m (Nat.le_of_succ_le hm) F μ
        ((C.cells m (Nat.le_of_succ_le hm)).cubeOf x)) (f.localFields P F i μ x) := by
  induction f with
  | zero => exact absurd hx (Set.notMem_empty _)
  | @step n ℓ f hk σ hLR ih =>
    by_cases hi : i = n + 1
    · subst hi
      rw [boundaryBonds_step_self] at hx
      have h1 := hx
      rw [boundaryBonds_of_one_le _ (Nat.succ_pos n) hk] at h1
      obtain ⟨b, -, hbx⟩ := h1.2
      have e1 : b.1 = μ := congrArg Prod.fst hbx
      have e2 : (C.cells n hk.le).centre b.2 = x := congrArg Prod.snd hbx
      clear h1 hbx
      subst e1 e2
      have hτ : ∀ z, (ℓ.step σ hLR).toDomainSeq.stepTransport P.toBoundaryNumbers n F z = 1 := fun z => by
        by_cases hz : z ∈ (ℓ.step σ hLR).toDomainSeq.Ω (n + 1)
        · rw [DomainSeq.stepTransport_of_mem hz]
          refine hax z n ?_
          by_contra hlt
          exact (Finset.mem_sdiff.1 ((ℓ.step σ hLR).toDomainSeq.mem_sdiff_sc z)).2 ((ℓ.step σ hLR).toDomainSeq.Ω_anti (by omega) hz)
        · exact DomainSeq.stepTransport_of_notMem hz
      have hcen : (C.cells n hk.le).cubeOf ((C.cells n hk.le).centre b.2) = b.2 := CubeGrid.cubeOf_centre (g := C.cells n hk.le) b.2
      refine ⟨n, hk, rfl, (congrArg (C.cells n hk.le).centre hcen).symm, ?_⟩
      rw [localFields, Function.update_self]
      beta_reduce
      rw [hcen, boundaryFields_step_self]
      refine (stepBoundaryField_fineBond (hn := hk) (F := F) hx).trans ?_
      rw [DomainSeq.covariantBoundaryField_eq_boundaryFieldOfFields (hτ _) (hτ _)]
      rfl
    · rw [boundaryBonds_step_of_ne f hk σ hLR hi] at hx
      rw [boundaryFields_step_of_ne f hk σ hLR _ hi, localFields, Function.update_of_ne hi]
      exact ih (hax.mono (Ω_subset_step_Ω ℓ σ hLR)) hx
  | @operation n ℓ f ρ hLR ih =>
    rw [boundaryFields_operation f ρ hLR _ i μ hx.2]
    exact ih (hax.mono (Ω_subset_rLabel_Ω ρ hLR)) hx.1

/-- **The local values of two configurations with the same averages in `A`** (Core, the remark before `prop:boundary-potentials`) agree at the bonds of
`𝖲_i` in `A`. -/
theorem localFields_eq [NeZero N] (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc) (ha₁ : 0 ≤ P.a₁v) (ha₀ : 0 ≤ P.a₀v)
    (hc : P.a₀v ≤ regAvgSmallConst G P.r C.L) (hM₂ : (C.L + 9) * C.M₂ ≤ C.M) {F F' : GField G C.size} {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation)
    {A : Finset (Site C.size)} (hsep : ∀ x y, x ∉ ℓ.Λ n → y ∉ ℓ.Λ n → Blocks.dinf x y ≤ 3 * C.L ^ n → x ∈ A → y ∈ A)
    (hF : ∀ j (hj : j ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds j hj, (C.cells j hj).centre b.2 ∈ A →
      (C.cells j hj).centre (b.2 + unit _ b.1) ∈ A → fieldAverage C.toScales P.hr j hj F b.1 b.2 = fieldAverage C.toScales P.hr j hj F' b.1 b.2)
    (hd : f.IsBoundaryDefined P F) (hd' : f.IsBoundaryDefined P F') {i : ℕ} {μ : Fin 4} {x : Site C.size} (hx : (μ, x) ∈ f.boundaryBonds i)
    (hxA : x ∈ A) : f.localFields P F i μ x = f.localFields P F' i μ x := by
  induction f generalizing A with
  | zero => rfl
  | @step n ℓ f hk σ hLR ih =>
    obtain ⟨hf, hWL, hW, ⟨B₃, hM⟩, hV⟩ := hd
    obtain ⟨hf', -, -, -, hV'⟩ := hd'
    by_cases hi : i = n + 1
    · subst hi
      rw [boundaryBonds_step_self] at hx
      have h1 := hx
      rw [boundaryBonds_of_one_le _ (Nat.succ_pos n) hk] at h1
      obtain ⟨b, -, hbx⟩ := h1.2
      have e1 : b.1 = μ := congrArg Prod.fst hbx
      have e2 : (C.cells n hk.le).centre b.2 = x := congrArg Prod.snd hbx
      clear h1 hbx
      subst e1 e2
      obtain ⟨hY, hY'⟩ := centre_mem_boundaryRegion_of_mem_boundaryBonds (b := b) hM₂ hx
      rw [localFields, localFields, Function.update_self, Function.update_self]
      have hcen : (C.cells n hk.le).cubeOf ((C.cells n hk.le).centre b.2) = b.2 := CubeGrid.cubeOf_centre (g := C.cells n hk.le) b.2
      beta_reduce
      rw [hcen]
      exact step_localisedField_eq hRM hWL hW hM ha₁ ha₀ hc hV hV' hsep hF hY hY' hxA
    · rw [boundaryBonds_step_of_ne f hk σ hLR hi] at hx
      rw [localFields, localFields, Function.update_of_ne hi, Function.update_of_ne hi]
      have hΛ : (ℓ.step σ hLR).Λ n = ℓ.Λ n := step_Λ_of_ne σ hLR (by omega)
      have hΩΛ : (ℓ.step σ hLR).Ω (n + 1) ⊆ ℓ.Λ n := hΛ ▸ (ℓ.step σ hLR).Ω_succ_subset_Λ n
      have hΛ' : ∀ {z}, z ∉ ℓ.Λ n → z ∉ (ℓ.step σ hLR).Λ (n + 1) := fun hz h => hz (hΩΛ ((ℓ.step σ hLR).Λ_subset_Ω _ h))
      refine ih (A := A \ (ℓ.step σ hLR).Ω (n + 1)) (fun y z hy hz hyz hyA => ?_) (fun j hj b hb h1 h2 => ?_) hf hf' hx (mem_sdiff.2 ⟨hxA, fun h => ?_⟩)
      · refine mem_sdiff.2 ⟨hsep y z (hΛ' hy) (hΛ' hz) (hyz.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right C.L_pos n.le_succ))) (mem_sdiff.1 hyA).1,
          fun h => hz (hΩΛ h)⟩
      · obtain ⟨h1, h1'⟩ := mem_sdiff.1 h1
        obtain ⟨h2, h2'⟩ := mem_sdiff.1 h2
        obtain ⟨h3, h4, h5⟩ := ℓ.toDomainSeq.mem_layerBonds.1 hb
        have hjn : j ≤ n := by
          by_contra hlt
          have h6 : ℓ.toDomainSeq.Ω j = ∅ := ℓ.Ω_of_lt j (by omega)
          rw [h6] at h3
          simp at h3
        have hΩj : (ℓ.step σ hLR).toDomainSeq.Ω j = ℓ.toDomainSeq.Ω j := step_Ω_of_ne σ hLR (by omega)
        refine hF j hj b ((ℓ.step σ hLR).toDomainSeq.mem_layerBonds.2 ⟨hΩj.symm ▸ h3, ?_⟩) h1 h2
        rcases Nat.lt_or_ge j n with h | h
        · have hΩj' : (ℓ.step σ hLR).toDomainSeq.Ω (j + 1) = ℓ.toDomainSeq.Ω (j + 1) := step_Ω_of_ne σ hLR (by omega)
          rw [hΩj']
          exact ⟨h4, h5⟩
        · obtain rfl : j = n := le_antisymm hjn h
          exact ⟨h1', h2'⟩
      · exact f.notMem_Λ_of_mem_boundaryBonds hM₂ hx (hΩΛ h)
  | @operation n ℓ f ρ hLR ih =>
    rw [localFields, localFields]
    have hΛ' : ∀ {z}, z ∉ ℓ.Λ n → z ∉ ρ.region → z ∉ (ℓ.rLabel ρ hLR).Λ n := fun hz hz' h => by
      rw [rLabel_Λ_self, mem_union] at h
      exact h.elim hz fun h => hz' (ρ.firstRegion_subset_region h)
    refine ih (A := A \ ρ.region) (fun y z hy hz hyz hyA => ?_) (fun j hj b hb h1 h2 => ?_) hd hd' hx.1 (mem_sdiff.2 ⟨hxA, hx.2⟩)
    · obtain ⟨hyA, hyρ⟩ := mem_sdiff.1 hyA
      have hzρ : z ∉ ρ.region := fun h => by
        have h1 := ρ.distGE_region z h y (mem_sdiff.2 ⟨mem_compl.2 hy, hyρ⟩)
        rw [Blocks.dinf_comm] at h1
        have h2 : 3 ≤ C.M * C.R n := by
          have h3 : C.L ^ 1 ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos (by have := P.eMc_add_two_le; omega)
          have h4 := C.three_le_L
          rw [pow_one] at h3
          exact (h4.trans h3).trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
        have h3 := Nat.mul_le_mul_right (C.L ^ n) h2
        have h4 : 0 < C.L ^ n := pow_pos C.L_pos _
        omega
      exact mem_sdiff.2 ⟨hsep y z (hΛ' hy hyρ) (hΛ' hz hzρ) hyz hyA, hzρ⟩
    · obtain ⟨h1, h1'⟩ := mem_sdiff.1 h1
      obtain ⟨h2, h2'⟩ := mem_sdiff.1 h2
      obtain ⟨h3, h4, h5⟩ := ℓ.toDomainSeq.mem_layerBonds.1 hb
      have hΩ : ∀ {l} {z : Site C.size}, z ∉ ρ.region → z ∉ ℓ.toDomainSeq.Ω l → z ∉ (ℓ.rLabel ρ hLR).toDomainSeq.Ω l := fun {l z} hz hzl h => by
        have h6 : z ∈ (ℓ.rLabel ρ hLR).Ω l := h
        by_cases hl : l ≤ n
        · rw [rLabel_Ω_of_le _ _ hl, mem_union] at h6
          exact h6.elim hzl hz
        · rw [(ℓ.rLabel ρ hLR).Ω_of_lt l (by omega)] at h6
          exact notMem_empty _ h6
      exact hF j hj b ((ℓ.rLabel ρ hLR).toDomainSeq.mem_layerBonds.2
        ⟨h3.imp (fun h => Ω_subset_rLabel_Ω ρ hLR j h) fun h => Ω_subset_rLabel_Ω ρ hLR j h, hΩ h1' h4, hΩ h2' h5⟩) h1 h2

end Formation

end Label

end WilsonLoop

end CoreLean

end
