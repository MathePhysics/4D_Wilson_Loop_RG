import CoreLean.BlockFormBumpAverage
import CoreLean.WalkConstrLocal

/-! Support of the entries of the average of the concrete transported bump
field. An entry can only preserve scale or raise it by one. -/

namespace CoreLean
namespace BlockFormDirichlet
namespace LayerBump

open Lattices SequenceAverages SequenceIndex SFBounds

variable (S : SeqDom) {N : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The field due to one layer datum, with the manuscript's coefficient and transport. -/
noncomputable def singleBump (U : Config N (SequenceAverages.N0 S)) (c : LBond S) (Z : Mat) :
    Form1 N (SequenceAverages.N0 S) :=
  fun i x => (coefficient S c i x : ℂ) • Ad (U.hol (transportPath S c x)) Z

/-- The actual entry of the averaged bump field from source layer bond `c` to row `b`. -/
noncomputable def averagedBump (U : Config N (SequenceAverages.N0 S)) (b c : LBond S) (Z : Mat) : Mat :=
  Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U (singleBump S U c Z) b

/-- The fine coordinates of the initial endpoint of a layer bond. -/
noncomputable def rowIndex (b : LBond S) : ℕ × Fine × Fin 4 :=
  (b.scale, initialFine S b, b.1.2.2)

private lemma row_layerBond (b : LBond S) : S.IsLayerBond b.scale b.1.2.1 b.1.2.2 := by
  unfold SeqDom.IsLayerBond
  rw [SFBounds.bend_eq_step]
  exact b.property.2

lemma rowIndex_mem (b : LBond S) : rowIndex S b ∈ QB S := by
  classical
  have hb := row_layerBond S b
  simp only [rowIndex, QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, and_true]
  have hj : b.scale ≤ S.k := b.property.1
  refine ⟨?_, initialFine_inLat S b, ?_⟩
  · omega
  · rw [ef_initialFine]
    exact hb

lemma qseq_rowIndex (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (b : LBond S) :
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b =
      Qat S U A (rowIndex S b) := by
  have hj : b.scale ≤ S.k := b.property.1
  have hl := initialFine_inLat S b
  rw [rowIndex, Qseq_apply, Qat_eq S U A hl]
  have hc := crd_ef S (j := b.scale) hj hl
  rw [ef_initialFine] at hc
  change MultiscaleAverages.Qcomp (hS S) S.mT S.k (fun _ => True)
    (fun W => LogM (W : Mat)) U b.scale A b.1.2.2 (crd S b.scale b.1.2.1) = _
  rw [hc]

/-- A nonzero averaged bump has a fine bond in the intersection of the row
and bump supports. -/
theorem nonzero_entry_has_bond [NeZero N]
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (b c : LBond S) (Z : Mat)
    (h : averagedBump S U b c Z ≠ 0) :
    ∃ e ∈ Bq S b.scale (initialFine S b) b.1.2.2, coefficient S c e.2 e.1 ≠ 0 := by
  classical
  by_contra hh
  have hz : ∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2, coefficient S c e.2 e.1 = 0 := by
    intro e he
    by_contra he'
    exact hh ⟨e, he, he'⟩
  have heq := Qat_congrB_active S hn U (singleBump S U c Z) 0 (rowIndex_mem S b)
    (fun e he => by simp [singleBump, hz e he])
  have hzero : Qat S U 0 (rowIndex S b) = 0 := by
    rw [← qseq_rowIndex S U 0 b, map_zero]
    rfl
  apply h
  unfold averagedBump
  rw [qseq_rowIndex, heq, hzero]

private lemma box_site_endpoint (b : LBond S) {x : Fine}
    (hx : x ∈ Xc S b.scale (initialFine S b) b.1.2.2) :
    ∃ z : Fine, (S.ef z = b.1.2.1 ∨ S.ef z = S.bend b.scale b.1.2.1 b.1.2.2) ∧
      Blocks.InLat S.L b.scale z ∧ x ∈ SmallFieldBlocks.Blk S.toDomSeq b.scale z := by
  have hl := initialFine_inLat S b
  rcases Finset.mem_union.mp hx with hx₀ | hx₁
  · exact ⟨initialFine S b, Or.inl (ef_initialFine S b), hl, hx₀⟩
  · have he : S.ef (ynext S b.scale (initialFine S b) b.1.2.2) =
        S.bend b.scale b.1.2.1 b.1.2.2 := by
      rw [ef_ynext, ef_initialFine]
      rfl
    exact ⟨_, Or.inr he, inLat_ynext S hl _, hx₁⟩

/-- In a nonzero raising entry, the coarse cell of the source centre is
centred at one of the endpoints of the row bond. -/
theorem raising_center_coarse_active [NeZero N]
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (b c : LBond S) (Z : Mat)
    (hs : c.scale + 1 = b.scale) (h : averagedBump S U b c Z ≠ 0) :
    Blocks.cen S.L b.scale (crd S 0 (center S c)) = initialFine S b ∨
      Blocks.cen S.L b.scale (crd S 0 (center S c)) =
        ynext S b.scale (initialFine S b) b.1.2.2 := by
  obtain ⟨⟨x, i⟩, hb, hφ⟩ := nonzero_entry_has_bond S hn U b c Z h
  have hx : x ∈ Xc S b.scale (initialFine S b) b.1.2.2 := by
    classical
    exact (Finset.mem_filter.mp hb).2.1
  have hsrc : Blocks.cen S.L c.scale x = crd S 0 (center S c) :=
    (Finset.mem_filter.mp ((mem_centerBlock S c x).mpr (coefficient_center_block S c hφ).2)).2
  have hnest : Blocks.cen S.L b.scale (Blocks.cen S.L c.scale x) =
      Blocks.cen S.L b.scale x := by
    rw [← hs]
    funext i
    have hj : c.scale + 1 ≤ S.k := hs.symm ▸ b.property.1
    exact Blocks.cen1_cen1 S.L_odd ((S.toDomSeq).dvd_N hj) (x i)
  rw [hsrc] at hnest
  rw [hnest]
  rcases Finset.mem_union.mp hx with hh | hh
  · exact Or.inl (Finset.mem_filter.mp hh).2
  · exact Or.inr (Finset.mem_filter.mp hh).2

/-- Version with a bound on the whole sequence of levels. -/
theorem raising_center_coarse [NeZero N]
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (b c : LBond S) (Z : Mat)
    (hs : c.scale + 1 = b.scale) (h : averagedBump S U b c Z ≠ 0) :
    Blocks.cen S.L b.scale (crd S 0 (center S c)) = initialFine S b ∨
      Blocks.cen S.L b.scale (crd S 0 (center S c)) =
        ynext S b.scale (initialFine S b) b.1.2.2 := by
  exact raising_center_coarse_active S (fun l _ => hn l) U b c Z hs h

set_option maxHeartbeats 2400000 in
/-- A nonzero entry of the averaged field has either the same scale, with the
source centre at a row endpoint, or the next larger row scale. In the latter
case an exterior endpoint of the row is within half the sum of the two
spacings of the source centre. -/
theorem averagedBump_support_active [NeZero N]
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (b c : LBond S) (Z : Mat)
    (h : averagedBump S U b c Z ≠ 0) :
    (c.scale = b.scale ∧
      (center S c = b.1.2.1 ∨ center S c = S.bend b.scale b.1.2.1 b.1.2.2)) ∨
    (c.scale + 1 = b.scale ∧ ∃ e : Tor (ellT S.L S.mT),
      (e = b.1.2.1 ∨ e = S.bend b.scale b.1.2.1 b.1.2.2) ∧
      e ∉ S.Ω b.scale ∧ dist e (center S c) ≤ (b.ac + c.ac) / 2) := by
  obtain ⟨⟨x, i⟩, he, hφ⟩ := nonzero_entry_has_bond S hn U b c Z h
  have hx : x ∈ Xc S b.scale (initialFine S b) b.1.2.2 := by
    classical
    exact (Finset.mem_filter.mp he).2.1
  obtain ⟨z, hz, hzLat, hxB⟩ := box_site_endpoint S b hx
  have hj : b.scale ≤ S.k := b.property.1
  have hxφ := (coefficient_center_block S c hφ).2
  have hsc : (S.toDomSeq).sc x = c.scale := scale_of_cell S c hxφ
  have hcen : Blocks.cen S.L b.scale x = z := (Finset.mem_filter.mp hxB).2
  have hxT : S.ef x ∈ S.blocks b.scale b.1.2.1 b.1.2.2 := by
    have hh := (mem_Xc_iff S (j := b.scale) hj (initialFine_inLat S b) b.1.2.2 x).mp hx
    rwa [ef_initialFine] at hh
  have hlow : b.scale - 1 ≤ c.scale := by
    have hh : x ∈ (S.toDomSeq).Ω (b.scale - 1) :=
      S.layer_bonds_ii hRM (row_layerBond S b) hxT
    have hle := ((S.toDomSeq).mem_iff x _).mp hh
    rwa [hsc] at hle
  have hzn : z ∉ (S.toDomSeq).Ω (b.scale + 1) := by
    change S.ef z ∉ S.Ω (b.scale + 1)
    rcases hz with he' | he'
    · rw [he']
      exact (row_layerBond S b).2.2.1
    · rw [he']
      exact (row_layerBond S b).2.2.2
  have hxn : x ∉ (S.toDomSeq).Ω (b.scale + 1) := by
    intro hh
    by_cases hj' : b.scale + 1 ≤ S.k
    · have hcent := ((S.toDomSeq).cells_succ (j := b.scale) hj' x).mp hh
      exact hzn (by simpa only [SeqDom.toDomSeq_L, hcen] using hcent)
    · have hjk : (S.toDomSeq).k < b.scale + 1 := by simpa using Nat.lt_of_not_ge hj'
      rw [(S.toDomSeq).Ω_empty hjk] at hh
      exact hh
  have hhigh : c.scale ≤ b.scale := by
    have hh : ¬ b.scale + 1 ≤ c.scale := by
      intro hle
      apply hxn
      apply ((S.toDomSeq).mem_iff x _).mpr
      rwa [hsc]
    omega
  by_cases heq : c.scale = b.scale
  · have hother : Blocks.cen S.L c.scale x = crd S 0 (center S c) :=
      (Finset.mem_filter.mp ((mem_centerBlock S c x).mpr hxφ)).2
    rw [heq, hcen] at hother
    have he' : S.ef z = center S c := by
      rw [hother, ef_crd0 S (T_zero_of_mem S (center_mem_lattice S c))]
    rw [he'] at hz
    exact Or.inl ⟨heq, hz⟩
  · have hstep : c.scale + 1 = b.scale := by omega
    have hze : S.ef z ∉ S.Ω b.scale := by
      intro hh
      have hcz : Blocks.cen (S.toDomSeq).L b.scale x ∈ (S.toDomSeq).Ω b.scale := by
        simpa only [SeqDom.toDomSeq_L, hcen] using
          (S.mem_toDomSeq_Ω.mpr hh : z ∈ (S.toDomSeq).Ω b.scale)
      have hxΩ := ((S.toDomSeq).cells b.scale hj x).mpr hcz
      have hle := ((S.toDomSeq).mem_iff x _).mp hxΩ
      rw [hsc] at hle
      omega
    refine Or.inr ⟨hstep, S.ef z, hz, hze, ?_⟩
    have hxz : S.ef x ∈ S.Δy (b.scale, S.ef z) :=
      (mem_Blk_iff S (j := b.scale) hj hzLat x).mp hxB
    have hd₀ : dist (S.ef x) (S.ef z) ≤ b.ac / 2 := S.mem_Δ_dist hxz
    have hd₁ : dist (S.ef x) (center S c) ≤ c.ac / 2 := S.mem_Δ_dist hxφ
    refine (dist_triangle _ (S.ef x) _).trans ?_
    rw [dist_comm (S.ef z) (S.ef x)]
    linarith

/-- Version with a bound on the whole sequence of levels. -/
theorem averagedBump_support [NeZero N]
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (b c : LBond S) (Z : Mat)
    (h : averagedBump S U b c Z ≠ 0) :
    (c.scale = b.scale ∧
      (center S c = b.1.2.1 ∨ center S c = S.bend b.scale b.1.2.1 b.1.2.2)) ∨
    (c.scale + 1 = b.scale ∧ ∃ e : Tor (ellT S.L S.mT),
      (e = b.1.2.1 ∨ e = S.bend b.scale b.1.2.1 b.1.2.2) ∧
      e ∉ S.Ω b.scale ∧ dist e (center S c) ≤ (b.ac + c.ac) / 2) := by
  exact averagedBump_support_active S hRM (fun l _ => hn l) U b c Z h

private lemma distance_between_endpoints (b : LBond S) {e f : Tor (ellT S.L S.mT)}
    (he : e = b.1.2.1 ∨ e = S.bend b.scale b.1.2.1 b.1.2.2)
    (hf : f = b.1.2.1 ∨ f = S.bend b.scale b.1.2.1 b.1.2.2) : dist e f ≤ b.ac := by
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · simpa using (LBond.ac_pos b).le
  · exact S.dist_bend b.scale b.1.2.1 b.1.2.2
  · rw [dist_comm]
    exact S.dist_bend b.scale b.1.2.1 b.1.2.2
  · simpa using (LBond.ac_pos b).le

set_option maxHeartbeats 2400000 in
/-- Two successive scale-raising entries have zero composite. The exterior
endpoint of the intermediate bond would otherwise lie within three larger
spacings of the last layer domain, contradicting separation. -/
theorem averagedBump_two_raises_zero_active [NeZero N]
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (b c d : LBond S)
    (hbc : c.scale + 1 = b.scale) (hcd : d.scale + 1 = c.scale) (Z : Mat) :
    averagedBump S U b c (averagedBump S U c d Z) = 0 := by
  by_contra h
  have hinner : averagedBump S U c d Z ≠ 0 := by
    intro hzero
    apply h
    rw [hzero]
    have hs : singleBump S U c (0 : Mat) = 0 := by
      funext i x
      simp [singleBump, Ad]
    simp [averagedBump, hs]
  have hRM' : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  obtain ⟨_, e, he, _, hdist⟩ :=
    (averagedBump_support_active S hRM' hn U b c _ h).resolve_left (fun hsame => by omega)
  obtain ⟨_, e', he', he'out, _⟩ :=
    (averagedBump_support_active S hRM' hn U c d _ hinner).resolve_left (fun hsame => by omega)
  obtain ⟨f, hf, hfΩ⟩ : ∃ f : Tor (ellT S.L S.mT),
      (f = b.1.2.1 ∨ f = S.bend b.scale b.1.2.1 b.1.2.2) ∧ f ∈ S.Ω b.scale := by
    rcases (row_layerBond S b).2.1 with hh | hh
    · exact ⟨b.1.2.1, Or.inl rfl, hh⟩
    · exact ⟨_, Or.inr rfl, hh⟩
  have hcent : center S c = c.1.2.1 ∨ center S c = S.bend c.scale c.1.2.1 c.1.2.2 := by
    classical
    unfold center
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hle : c.ac ≤ b.ac :=
    S.sp_mono (show c.scale ≤ b.scale by omega)
  have he'f : dist e' f ≤ 3 * b.ac := by
    have h₀ := distance_between_endpoints S c he' hcent
    have h₁ := distance_between_endpoints S b he hf
    have ht := dist_triangle (center S c) e f
    rw [dist_comm (center S c) e] at ht
    linarith [dist_triangle e' (center S c) f]
  have he'Ω := S.layer_bonds_i_four hRM (j := b.scale) b.property.1 hfΩ he'f
  rw [show b.scale - 1 = c.scale by omega] at he'Ω
  exact he'out he'Ω

/-- Version with a bound on the whole sequence of levels. -/
theorem averagedBump_two_raises_zero [NeZero N]
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (b c d : LBond S)
    (hbc : c.scale + 1 = b.scale) (hcd : d.scale + 1 = c.scale) (Z : Mat) :
    averagedBump S U b c (averagedBump S U c d Z) = 0 := by
  exact averagedBump_two_raises_zero_active S hRM (fun l _ => hn l) U b c d hbc hcd Z

open scoped Matrix.Norms.L2Operator in
private noncomputable def singleBumpLinear (U : Config N (SequenceAverages.N0 S)) (c : LBond S) :
    Mat →ₗ[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearMap.pi fun i => LinearMap.pi fun x =>
    (coefficient S c i x : ℂ) • (RelativeAverage.AdL (U.hol (transportPath S c x))).toLinearMap

private noncomputable def averagedEntry (U : Config N (SequenceAverages.N0 S)) (b c : LBond S) :
    Mat →ₗ[ℂ] Mat :=
  LinearMap.proj b ∘ₗ
    (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U) ∘ₗ singleBumpLinear S U c

private lemma averagedEntry_apply (U : Config N (SequenceAverages.N0 S)) (b c : LBond S) (Z : Mat) :
    averagedEntry S U b c Z = averagedBump S U b c Z := rfl

noncomputable def raisingEntry (U : Config N (SequenceAverages.N0 S)) (b c : LBond S) :
    Mat →ₗ[ℂ] Mat :=
  if c.scale + 1 = b.scale then averagedEntry S U b c else 0

lemma raisingEntry_apply_of_next (U : Config N (SequenceAverages.N0 S)) (b c : LBond S)
    (hs : c.scale + 1 = b.scale) (Z : Mat) :
    raisingEntry S U b c Z = averagedBump S U b c Z := by
  simp [raisingEntry, hs, averagedEntry_apply]

/-- The scale-raising part `E₁` of the concrete averaged bump field. -/
noncomputable def raisingError (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (LBond S → Mat) :=
  LinearMap.pi fun b => ∑ c, raisingEntry S U b c ∘ₗ LinearMap.proj c

lemma raisingError_apply (U : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat) (b : LBond S) :
    raisingError S U ν b = ∑ c, raisingEntry S U b c (ν c) := by
  simp only [raisingError, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

/-- The concrete scale-raising error squares to zero. -/
theorem raisingError_sq_zero_active [NeZero N]
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) :
    raisingError S U * raisingError S U = 0 := by
  apply LinearMap.ext
  intro ν
  funext b
  change raisingError S U (raisingError S U ν) b = 0
  simp only [raisingError_apply, map_sum]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  unfold raisingEntry
  split_ifs with hc hd
  · rw [averagedEntry_apply, averagedEntry_apply]
    exact averagedBump_two_raises_zero_active S hRM hn U b c d hc hd (ν d)
  · rw [LinearMap.zero_apply, map_zero]
  all_goals simp only [LinearMap.zero_apply]

/-- Version with a bound on the whole sequence of levels. -/
theorem raisingError_sq_zero [NeZero N]
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) :
    raisingError S U * raisingError S U = 0 := by
  exact raisingError_sq_zero_active S hRM (fun l _ => hn l) U

/-- The same-scale part less the identity, `E₀` of the averaged bump field. -/
noncomputable def sameScaleError (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (LBond S → Mat) :=
  (LinearMap.pi fun b => ∑ c,
    (if c.scale = b.scale then averagedEntry S U b c else 0) ∘ₗ LinearMap.proj c) - 1

/-- An entry of `E₀`, with the identity subtracted on the diagonal. -/
noncomputable def sameScaleEntry (U : Config N (SequenceAverages.N0 S)) (b c : LBond S) :
    Mat →ₗ[ℂ] Mat := by
  classical
  exact (if c.scale = b.scale then averagedEntry S U b c else 0) -
    (if c = b then LinearMap.id else 0)

open scoped Classical in
lemma sameScaleEntry_apply (U : Config N (SequenceAverages.N0 S)) (b c : LBond S)
    (Z : Mat) : sameScaleEntry S U b c Z =
      (if c.scale = b.scale then averagedBump S U b c Z else 0) - (if c = b then Z else 0) := by
  simp only [sameScaleEntry, LinearMap.sub_apply]
  split_ifs <;> simp [averagedEntry_apply]

lemma sameScaleError_apply (U : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat)
    (b : LBond S) : sameScaleError S U ν b = ∑ c, sameScaleEntry S U b c (ν c) := by
  classical
  simp only [sameScaleError, LinearMap.sub_apply, Pi.sub_apply, one_apply_eq_self,
    LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    sameScaleEntry_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c.scale = b.scale <;> simp [h, averagedEntry_apply]

/-- At scale zero both the average and its application to the single-site
bump are the identity. The same-scale error therefore vanishes on that row. -/
theorem sameScaleEntry_scale_zero (U : Config N (SequenceAverages.N0 S)) (b c : LBond S)
    (hb : b.scale = 0) : sameScaleEntry S U b c = 0 := by
  classical
  apply LinearMap.ext
  intro Z
  rw [sameScaleEntry_apply, LinearMap.zero_apply]
  by_cases hs : c.scale = b.scale
  · rw [ite_eq_left hs]
    have hc := hs.trans hb
    rw [averagedBump, Qseq_scale_zero _ _ _ _ _ _ hb]
    by_cases he : c = b
    · subst c
      have hpath : transportPath S b (crd S 0 b.1.2.1) = [] := by
        apply List.length_eq_zero_iff.mp
        rw [transportPath_length, Transports.d1_self]
      simp [coefficient, singleBump, hb, hpath, Ad]
    · have hf : ¬(b.1.2.2 = c.1.2.2 ∧ crd S 0 b.1.2.1 = crd S 0 c.1.2.1) := by
        rintro ⟨hdir, hsite⟩
        apply he
        have ht : c.1.2.1 = b.1.2.1 := by
          have hh := congrArg S.ef hsite.symm
          change S.ef (initialFine S c) = S.ef (initialFine S b) at hh
          simpa only [ef_initialFine] using hh
        exact Subtype.ext (Prod.ext hs (Prod.ext ht hdir.symm))
      simp [singleBump, coefficient, hc, he, hf]
  · have he : c ≠ b := fun h => hs (congrArg LBond.scale h)
    simp [hs, he]

/-- The average of the transported bump field is the identity plus the
same-scale and scale-raising errors. -/
theorem averagedField_decomposition_active [NeZero N]
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat) :
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U (field S U ν) =
      ν + sameScaleError S U ν + raisingError S U ν := by
  have hfield : field S U ν = ∑ c, singleBump S U c (ν c) := by
    funext i x
    simp only [field, singleBump, Finset.sum_apply]
  funext b
  rw [hfield, map_sum, Finset.sum_apply]
  have hcancel (x y : Mat) : x + (y - x) = y := by abel
  simp only [Pi.add_apply, sameScaleError, LinearMap.sub_apply, Pi.sub_apply,
    one_apply_eq_self, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, raisingError_apply, hcancel,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  change averagedBump S U b c (ν c) = _
  by_cases hc : c.scale = b.scale
  · simp [hc, raisingEntry, averagedEntry_apply]
  · by_cases he : c.scale + 1 = b.scale
    · simp [hc, raisingEntry, he, averagedEntry_apply]
    · have hzero : averagedBump S U b c (ν c) = 0 := by
        by_contra hh
        rcases averagedBump_support_active S hRM hn U b c _ hh with ⟨hs, _⟩ | ⟨hs, _⟩
        · exact hc hs
        · exact he hs
      simp [hc, he, raisingEntry, hzero]

/-- Version with a bound on the whole sequence of levels. -/
theorem averagedField_decomposition [NeZero N]
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat) :
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U (field S U ν) =
      ν + sameScaleError S U ν + raisingError S U ν := by
  exact averagedField_decomposition_active S hRM (fun l _ => hn l) U ν

open scoped Matrix.Norms.L2Operator in
/-- The quantitative bound on the actual scale-raising entry from the local
kernel bound for the averaging operator. Its support contributes at most
the number of sites in one source cell. -/
theorem raisingEntry_bound_at {G : GaugeGroup N} (U : Config N (SequenceAverages.N0 S))
    (hU : LatticeKappa.IsGField G U) {CQ : ℝ} (hCQ : 0 ≤ CQ)
    (b c : LBond S) (hs : c.scale + 1 = b.scale)
    (hQ : ∀ (A : Form1 N (SequenceAverages.N0 S)),
      ‖Qat S U A (rowIndex S b)‖ ≤ CQ * (((S.L : ℝ) ^ b.scale) ^ 4)⁻¹ *
        ∑ e ∈ Bq S b.scale (initialFine S b) b.val.2.2, ‖A e.2 e.1‖)
    (Z : Mat) :
    ‖averagedBump S U b c Z‖ ≤ CQ * 1280 * ((S.L : ℝ) ^ 4)⁻¹ * ‖Z‖ := by
  classical
  let A := singleBump S U c Z
  let T := Bq S b.scale (initialFine S b) b.1.2.2
  let T' := T.filter (fun e => coefficient S c e.2 e.1 ≠ 0)
  have hsub : T' ⊆ T := Finset.filter_subset _ _
  have hcard : T'.card ≤ (S.L ^ c.scale) ^ 4 := by
    refine (Finset.card_le_card_of_injOn (fun e : Fine × Fin 4 => (e.2, e.1)) ?_ ?_).trans
      (bumpSupport_card S c)
    · intro e he
      exact (mem_bumpSupport S).mpr (Finset.mem_filter.mp he).2
    · intro a _ b' _ hh
      have h₀ := congrArg (fun e : Fin 4 × Fine => e.1) hh
      have h₁ := congrArg (fun e : Fin 4 × Fine => e.2) hh
      exact Prod.ext h₁ h₀
  have hsingle (e : Fine × Fin 4) : ‖A e.2 e.1‖ ≤ 1280 * ‖Z‖ := by
    have hu := G.unitary _ (hU.hol_mem (transportPath S c e.1))
    unfold A singleBump
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, SupportCont.opNorm_Ad_unitary hu]
    exact mul_le_mul_of_nonneg_right ((coefficient_le S c e.2 e.1).trans (by norm_num)) (norm_nonneg _)
  have hmass : ∑ e ∈ T, ‖A e.2 e.1‖ ≤ ((S.L : ℝ) ^ c.scale) ^ 4 * (1280 * ‖Z‖) := by
    have heq : ∑ e ∈ T', ‖A e.2 e.1‖ = ∑ e ∈ T, ‖A e.2 e.1‖ := by
      apply Finset.sum_subset hsub
      intro e he hn
      have hz : coefficient S c e.2 e.1 = 0 := by
        by_contra hh
        exact hn (Finset.mem_filter.mpr ⟨he, hh⟩)
      simp [A, singleBump, hz]
    rw [← heq]
    calc
      _ ≤ ∑ _ ∈ T', 1280 * ‖Z‖ := Finset.sum_le_sum fun e _ => hsingle e
      _ = (T'.card : ℝ) * (1280 * ‖Z‖) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hrow := hQ A
  change ‖Qat S U A (rowIndex S b)‖ ≤ CQ * (((S.L : ℝ) ^ b.scale) ^ 4)⁻¹ *
    ∑ e ∈ T, ‖A e.2 e.1‖ at hrow
  have hentry : averagedBump S U b c Z = Qat S U A (rowIndex S b) := qseq_rowIndex S U A b
  rw [hentry]
  refine hrow.trans ((mul_le_mul_of_nonneg_left hmass (by positivity)).trans (le_of_eq ?_))
  rw [← hs, pow_succ]
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  field_simp
  ring

open scoped Matrix.Norms.L2Operator in
/-- The quantitative scale-raising entry bound from the full collection of
averaging row bounds. -/
theorem raisingEntry_bound {G : GaugeGroup N} (U : Config N (SequenceAverages.N0 S))
    (hU : LatticeKappa.IsGField G U) {CQ : ℝ} (hCQ : 0 ≤ CQ)
    (hQ : ∀ (A : Form1 N (SequenceAverages.N0 S)) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U A q‖ ≤ CQ * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ e ∈ Bq S q.1 q.2.1 q.2.2, ‖A e.2 e.1‖)
    (b c : LBond S) (hs : c.scale + 1 = b.scale) (Z : Mat) :
    ‖averagedBump S U b c Z‖ ≤ CQ * 1280 * ((S.L : ℝ) ^ 4)⁻¹ * ‖Z‖ :=
  raisingEntry_bound_at S U hU hCQ b c hs (fun A => hQ A (rowIndex S b) (rowIndex_mem S b)) Z

/-- Applying the scale-raising correction once leaves precisely the same-scale
error in the average of the actual corrected field. -/
theorem correctedField_average [NeZero N]
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat) :
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U
      (field S U ((1 - raisingError S U) ν)) =
        ν + sameScaleError S U ((1 - raisingError S U) ν) := by
  have hRM' : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hsquare := LinearMap.congr_fun (raisingError_sq_zero S hRM hn U) ν
  change raisingError S U (raisingError S U ν) = 0 at hsquare
  rw [averagedField_decomposition S hRM' hn]
  simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, hsquare, sub_zero]
  abel

/-- The actual scale-raising correction preserves the support on the retained
layer bonds of a Dirichlet domain. -/
theorem correctedData_supported {ΩD : Set (Tor (ellT S.L S.mT))}
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hD : ∀ x ∈ S.Ω 1, ∀ z, dist z x ≤ 2 * sp S.L S.k 1 → z ∈ ΩD)
    (U : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat)
    (hν : ∀ c ∉ retainedLayerBonds S ΩD, ν c = 0)
    (b : LBond S) (hb : b ∉ retainedLayerBonds S ΩD) :
    ((1 - raisingError S U) ν) b = 0 := by
  simp only [LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply, raisingError_apply]
  exact test_correction_supported S hRM hD ν hν (raisingEntry S U)
    (fun b c h => by simp [raisingEntry, h]) b hb

end LayerBump
end BlockFormDirichlet
end CoreLean

