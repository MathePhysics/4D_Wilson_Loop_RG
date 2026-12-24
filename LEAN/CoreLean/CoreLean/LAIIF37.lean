module

public import CoreLean.NearCubeGeom
public import CoreLean.LP4Rep
public import CoreLean.DomainPair8
public import CoreLean.LASpaceLayer
public import CoreLean.PairTerms6
public import CoreLean.LAConsts
public import CoreLean.LACellPre
public import CoreLean.PairTerms5
public import CoreLean.LAIIF22
public import CoreLean.LAIIF26

@[expose] public section

/-! # The cubes of the step in `τ(Y)^{∼−2}` are the images of the cubes in `Y^{∼−2}`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the representatives of the cubes `□'₀ ⊂ τ(Y)^{∼−2}`
in the second setting at the transported critical data are those of the first setting carried by `τ`, which needs every
such cube to be the image of a cube `□₀ ⊂ Y^{∼−2}`.
* A union of cells of a grid lies in another as soon as its centres do (`cubesOf_sub_of_centres`): a centre lies in a
  cell of the other union, whose centre is a grid point within `s/2`, so the same one.
* A good cube `□'` of the step with `□'₀ ⊂ τ(Y)^{∼−2}` is the image of a good cube `□` with `□₀ ⊂ Y^{∼−2}`
  (`cube_pre_two`). The fine site of the corner of `□'` lies in `□'₀ ⊂ τ(Y)^{∼−2}`, so it is the image of a fine site of
  `Y^{∼−2} ⊂ Y`, which lies in a cell of `Y` and is deep (`near_deep`); the corner is the image of a grid point
  (`cellMap_pre`), the corner of a cube `□` carried to `□'` (`kPt_imgIdx`), good since `□'` is (`isGood_map`). A centre
  of `□₀` is a fine site whose image lies in `□'₀` (`cube0_map`), hence is the image of a fine site of `Y^{∼−2}`; as
  `τ` is injective on `X̂`, the centre lies in `Y^{∼−2}`, and so does `□₀` (`cubesOf_sub_of_centres`).
* The representative of `□'₀` at the transported data, and the derived minimiser there as a transform of the
  transported critical configuration by a gauge transformation which is `id` at the determining points, follow from
  those of the preimage cube `□₀` (`cube_inputs_grid`: `cube_pre_two`, `cube_inputs_transported'`, `cube0_minimal`,
  `hder_transported`; the restricted arguments of the derived minimiser by `derivedMinimiser_restrict`).
* `cubesOf_sub_of_centres`, `cube_pre_two`, `cube_inputs_grid`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices

variable (S : SeqDom)

/-- **A union of cells of a grid lies in another as soon as its centres do** (see the module documentation). -/
theorem cubesOf_sub_of_centres {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {CA CB : Set (Tor (ellT S.L S.mT))} (hA : CA ⊆ Lat (ellT S.L S.mT) s)
    (hB : CB ⊆ Lat (ellT S.L S.mT) s) (h : ∀ c ∈ CA, c ∈ cubesOf S s CB) :
    cubesOf S s CA ⊆ cubesOf S s CB := by
  intro y hy
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
  obtain ⟨c'', hc'', hcc⟩ := mem_iUnion₂.1 (h c hc)
  have hd : ‖c - c''‖ < s := by
    have := mem_cell.1 hcc
    linarith only [this, hs]
  have e : c = c'' := lat_eq_of_norm_lt S hs hM hp (hA hc) (hB hc'') hd
  exact mem_iUnion₂.2 ⟨c'', hc'', e ▸ hyc⟩

end RetainedSmallField

namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RetainedVariational WalkLocal SequenceOperators PairConcrete Blocks RetainedGauge MultiscaleAverages BlockPaths

namespace WGrid

variable {G : WGrid}

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)

include hmM hvd hdN hdN' h10 h10' in
/-- **A good cube of the step with `□'₀ ⊂ τ(Y)^{∼−2}` is the image of a good deep cube with `□₀ ⊂ Y^{∼−2}`** (see the
module documentation). -/
theorem cube_pre_two (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (hT2 : G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
        (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) =
      G.τ.map '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)))
    (hT2X : G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) ⊆ G.X)
    (k' : Fin 4 → Fin (stepQ G.S' G.n)) (hk' : IsGood G.S' G.n k')
    (h0 : cube0 G.S' G.n k' ⊆ tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) :
    ∃ (k : Fin 4 → Fin (stepQ G.S G.n))
      (_ : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
        ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X)
      (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X),
      IsGood G.S G.n k ∧ imgIdx hmM hvd hdN hdN' k hkX = k' ∧
        cube0 G.S G.n k ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hPa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := mul_nonneg (Nat.cast_nonneg _) ha.le
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hstep : stepSide G.S G.n = piSide (S := G.T) G.S.mM G.n := by
    unfold piSide gridSide stepSide; push_cast; rfl
  have hstep' : stepSide G.S' G.n = piSide (S := G.T') G.S.mM G.n := by
    unfold piSide gridSide stepSide; rw [hmM]; push_cast; rfl
  have hps : piSide (S := G.T) G.S.mM G.n = (P : ℝ) * SequenceAverages.a0 G.T := by
    rw [WalkFamilies.piSide_eq]; rfl
  -- the fine site of the corner of `□'` lies in `□'₀`
  have hsp' := stepSide_pos G.S' G.n
  have hz0' : kPt G.S' G.n k' ∈ cube0 G.S' G.n k' := by
    rw [cube0_eq_cell G.S' hmk' k', cornerPt_eq_offset, mem_cell]
    refine (pi_norm_le_iff_of_nonneg (by linarith only [hsp'])).2 fun ν => ?_
    simp only [Pi.sub_apply, sub_add_cancel_left, norm_neg]
    refine (norm_coe_le _).trans ?_
    rw [abs_of_nonneg (by linarith only [hsp'])]
    linarith only [hsp']
  have hlat' : kPt G.S' G.n k' ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM G.n) := by
    rw [← hstep']; exact kPt_lat G.S' G.n k'
  have hz' : G.T'.ef (crd G.T' 0 (kPt G.S' G.n k')) = kPt G.S' G.n k' := by
    have hkL := kPt_lat G.S' G.n k'
    rw [CoreLean.RetainedSmallField.stepSide_eq G.S' G.n] at hkL
    exact ef_crd_of_lat G.T' hkL
  -- it is the image of a fine site of `Y^{∼−2}`
  have hy' : crd G.T' 0 (kPt G.S' G.n k') ∈ G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) := by
    rw [Set.mem_preimage, hz']; exact h0 hz0'
  rw [hT2] at hy'
  obtain ⟨x, hxY, hτx⟩ := hy'
  have hxX : x ∈ G.X := hT2X hxY
  -- which lies in a cell of `Y` and is deep
  have hxYc : G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y :=
    RetainedUnit.tildeNeg_two_sub_walk G.S G.n G.mw G.hmw G.hC hab _ hxY
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxYc
  have hxc' : ‖G.T.ef x - c‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T := by
    have hm := mem_cell.1 hxc
    rw [hps] at hm
    linarith only [hm, hPa]
  have hdeep := near_deep (hR.lat c hc) (hR.deep c hc) hxc'
  -- the corner of `□'` is the image of a grid point, the corner of a cube `□`
  have hx0 : ofs x 0 ∈ G.X := by rw [GridMaps.ofs_zero]; exact hxX
  have hN0 : ∀ i, 2 * |(0 : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by
    rw [Pi.zero_apply, abs_zero, mul_zero]; exact Int.natCast_pos.2 (NeZero.pos _)
  have hN0' : ∀ i, 2 * |(0 : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
    rw [Pi.zero_apply, abs_zero, mul_zero]; exact Int.natCast_pos.2 (NeZero.pos _)
  have hcrd' : crd G.T' 0 (kPt G.S' G.n k') = ofs (G.τ.map x) 0 := by rw [GridMaps.ofs_zero, hτx]
  obtain ⟨c₀, hcL, hcc, hcm⟩ := cellMap_pre (a := G.S.mM) (b := G.n) hab hab'
    hvd hxX hN0 hN0' hx0 hlat' hcrd'
  have hcL' : c₀ ∈ Lat (ellT G.S.L G.S.mT) (stepSide G.S G.n) := by rw [hstep]; exact hcL
  set k := stepIdxOf G.S c₀ hcL' with hkdef
  have hkP : kPt G.S G.n k = c₀ := by
    funext ν; exact (stepIdxOf_spec G.S hmk c₀ hcL' ν).symm
  have hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * (P : ℤ)) → ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X := by
    intro w hw
    rw [hkP, hcc, GridMaps.ofs_zero]
    exact hdeep w hw
  have hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X := by
    have := hd 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  -- it is carried to `□'`
  have himg : imgIdx hmM hvd hdN hdN' k hkX = k' := by
    refine stepIdx_unique G.S' hmk' _ _ fun ν => ?_
    have e := kPt_imgIdx hmM hvd hdN hdN' hmk' k hkX
    rw [hkP, hcm] at e
    exact congrFun e ν
  -- it is good
  obtain ⟨M, hM, hMe, hp⟩ := hMs G.n le_rfl
  obtain ⟨M', hM', hMe', hp'⟩ := hMs' G.n le_rfl
  have hmk1 : G.n + 1 ≤ G.S.k := G.hjk
  have hmk1' : G.n + 1 ≤ G.S'.k := by rw [G.hk]; exact G.hjk
  have hgood : IsGood G.S G.n k := by
    refine (isGood_map le_rfl hmk1 hmk1' hmM hM hMe hp hM' hMe' hp' k k' (by rw [hkP, hcm]) ?_ ?_ ?_).2 hk'
    · linarith only [hsm, hP0]
    · linarith only [hsm', hP0]
    · intro t ht
      refine hd _ fun ν => ?_
      rw [abs_mul, abs_of_nonneg hP0]
      have h1 : |t ν| ≤ 9 := abs_le.2 ⟨by linarith only [(ht ν).1], (ht ν).2⟩
      calc (P : ℤ) * |t ν| ≤ (P : ℤ) * 9 := mul_le_mul_of_nonneg_left h1 hP0
        _ ≤ 12 * (P : ℤ) := by linarith only [hP0]
  refine ⟨k, hd, hkX, hgood, himg, ?_⟩
  -- `□₀ ⊂ Y^{∼−2}`: the centres of `□₀` lie in `Y^{∼−2}`
  obtain ⟨hWX, hWW⟩ := cube0_map hmM hvd hdN hdN' h10 h10' k hd hkX
  have hY1 : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) G.n) (stepCube G.S G.n k) := by
    obtain ⟨y, hy, e⟩ := isScaleCube_stepCube G.S G.n k
    rw [e]
    exact isCubeUnion_scaleCube G.S (gridSide_pos G.S G.S.mM G.n) y hy
  have hU : IsCubeUnion G.T (piSide (S := G.T) G.S.mM G.n) (cube0 G.S G.n k) := isCubeUnion_tildeIter G.S hY1 5
  obtain ⟨C, hC, hCe⟩ := hU
  have hs : 0 < piSide (S := G.T) G.S.mM G.n := piSide_pos G.S.mM G.n
  have hK : 0 < 2 * G.T.L ^ (G.T.mT + G.T.k - (G.S.mM + G.n)) := by have := G.T.Lpos; positivity
  have hpT := GridMaps.ellT_eq_piSide G.T hab
  rw [hCe]
  unfold tildeNeg cubeCompl
  refine cubesOf_sub_of_centres G.T hs hK (by exact_mod_cast hpT) hC (fun c hc => hc.1) fun c₁ hc₁ => ?_
  -- the centre is a fine site of `□₀`
  have hc₁L : c₁ ∈ Lat (ellT G.T.L G.T.mT) ((P : ℝ) * SequenceAverages.a0 G.T) := by rw [← hps]; exact hC hc₁
  have he₁ : G.T.ef (crd G.T 0 c₁) = c₁ := ef_crd_of_lat G.T hc₁L
  have hc₁0 : crd G.T 0 c₁ ∈ G.T.ef ⁻¹' cube0 G.S G.n k := by
    have hm : G.T.ef (crd G.T 0 c₁) ∈ cubesOf G.T (piSide (S := G.T) G.S.mM G.n) C := by
      rw [he₁]
      exact mem_iUnion₂.2 ⟨c₁, hc₁, mem_cell.2 (by rw [sub_self, norm_zero]; exact (half_pos hs).le)⟩
    rw [hCe]
    exact hm
  -- its image lies in `□'₀ ⊂ τ(Y)^{∼−2}`, hence is the image of a fine site of `Y^{∼−2}`
  have hτ₁ : G.τ.map (crd G.T 0 c₁) ∈ G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) := by
    have h1 : G.τ.map (crd G.T 0 c₁) ∈ G.T'.ef ⁻¹' cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) := by
      rw [← hWW]; exact mem_image_of_mem _ hc₁0
    rw [himg] at h1
    exact h0 h1
  rw [hT2] at hτ₁
  obtain ⟨x₁, hx₁, hτe⟩ := hτ₁
  have e₁ : x₁ = crd G.T 0 c₁ := G.τ.injOn (hT2X hx₁) (hWX hc₁0) hτe
  rw [← he₁, ← e₁]
  exact hx₁

include hmM hvd hdN hdN' h10 h10' in
/-- **The image of a good deep cube with `□₀ ⊂ Y^{∼−2}` has `□'₀ ⊂ τ(Y)^{∼−2}`**: the centres of the cells of `□'₀` are
images of fine sites of `□₀ ⊂ Y^{∼−2}` (`cube0_map`), so lie in `τ(Y)^{∼−2}` (`hT2`), and with them `□'₀`
(`cubesOf_sub_of_centres`). -/
theorem cube_img_two (hab' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hT2 : G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
        (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) =
      G.τ.map '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)))
    (k : Fin 4 → Fin (stepQ G.S G.n))
    (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X)
    (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X)
    (h0 : cube0 G.S G.n k ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) :
    cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) ⊆ tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) := by
  obtain ⟨-, hWW⟩ := cube0_map hmM hvd hdN hdN' h10 h10' k hd hkX
  -- `□'₀` is a union of cells of the grid of side `π_n` of `G.T'`
  have hY1 : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) G.n)
      (stepCube G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) := by
    obtain ⟨y, hy, e⟩ := isScaleCube_stepCube G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)
    rw [e]
    exact isCubeUnion_scaleCube G.S' (gridSide_pos G.S' G.S'.mM G.n) y hy
  have hU : IsCubeUnion G.T' (piSide (S := G.T') G.S'.mM G.n) (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) :=
    isCubeUnion_tildeIter G.S' hY1 5
  obtain ⟨C, hC, hCe⟩ := hU
  have hs : 0 < piSide (S := G.T') G.S'.mM G.n := piSide_pos G.S'.mM G.n
  have hK : 0 < 2 * G.T'.L ^ (G.T'.mT + G.T'.k - (G.S'.mM + G.n)) := by have := G.T'.Lpos; positivity
  have hpT := GridMaps.ellT_eq_piSide G.T' hab'
  rw [hCe]
  unfold tildeNeg cubeCompl
  refine cubesOf_sub_of_centres G.T' hs hK (by exact_mod_cast hpT) hC (fun c hc => hc.1) fun c₁ hc₁ => ?_
  -- the centre is a fine site of `□'₀`, the image of a fine site of `□₀ ⊂ Y^{∼−2}`
  have hc₁L : c₁ ∈ Lat (ellT G.T'.L G.T'.mT) (((G.T'.L ^ (G.S'.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T') := by
    rw [← piSide_eq_a0]; exact hC hc₁
  have he₁ : G.T'.ef (crd G.T' 0 c₁) = c₁ := ef_crd_of_lat G.T' hc₁L
  have hc₁0 : crd G.T' 0 c₁ ∈ G.T'.ef ⁻¹' cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) := by
    have hm : G.T'.ef (crd G.T' 0 c₁) ∈ cubesOf G.T' (piSide (S := G.T') G.S'.mM G.n) C := by
      rw [he₁]
      exact mem_iUnion₂.2 ⟨c₁, hc₁, mem_cell.2 (by rw [sub_self, norm_zero]; exact (half_pos hs).le)⟩
    rw [hCe]
    exact hm
  rw [← hWW] at hc₁0
  obtain ⟨x, hx, hτx⟩ := hc₁0
  have hτ : crd G.T' 0 c₁ ∈ G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) := by
    rw [hT2, ← hτx]
    exact mem_image_of_mem _ (h0 hx)
  rw [← he₁]
  exact hτ

variable {N : ℕ}

/-- **The cube inputs of the second setting at the transported data** (see the module documentation): for every good
cube `□'` of the step with `□'₀ ⊂ τ(Y)^{∼−2}`, the representative of `□'₀` at the transported data and the derived
minimiser there as a transform of the transported critical configuration, from those of the first setting. -/
theorem cube_inputs_grid [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h₀ : ℕ) (hh : 1 ≤ h₀) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ (c C r : ℝ), 0 < c ∧ (1 ≤ C ∧ C = (WGrid.cubeC Gg hG hGc hconn h₀ hh).2.1) ∧ (0 < r ∧ r = (WGrid.cubeC Gg hG hGc hconn h₀ hh).2.2) ∧
    ∀ (G : WGrid), hS G.T = h₀ →
    ∀ (hmM : G.S'.mM = G.S.mM) (_ : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (_ : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (_ : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (_ : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (_ : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S') (hmcS : Q.mc ≤ G.S'.mT)
      (_ : Q' = Q.transport G.S' G.hL hmM hmcS), Q.P.Good →
      C * Q.P.C_d * Q.P.aV1' ≤ Q.P.C_d' * min Q.P.aV1 r →
      (G.T.L : ℝ) ^ 2 * (Q.P.B₃ * (C * Q.P.C_d * Q.P.aV1')) ≤
        (WGrid.cubeC Gg hG hGc hconn h₀ hh).1 * Q.P.C_d' →
    ∀ (_ : GridSizesA G G.S.mM Q.mc (G.n + 1) Q.P.m₁) (_ : G.S.L * Q.P.R₂ * G.S.L ^ Q.P.m₁ ≤ G.S.L ^ Q.mc)
      (_ : Q.P.ϱ ≤ ((27 * G.S.L ^ Q.mc : ℕ) : ℝ)) (_ : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T.mT)
      (_ : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T'.mT)
      (_ : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T)
      (_ : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T')
      (_ : G.S.L = R₀.L) (_ : Q.P.SameNumbers P₀) (_ : Q.P.ϱ ≤ Q.layer.ϱb)
      (_ : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM)
      (_ : G.S.mM + G.n ≤ G.T.mT + G.T.k) (_ : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
      (_ : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
      (_ : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
      (_ : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
      (_ : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
      {Y : Finset (Tor (ellT G.T.L G.T.mT))} (_ : YRegion G Y)
      (_ : G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
          (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) =
        G.τ.map '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)))
      (_ : G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) ⊆ G.X)
      {α₀ α₁ : ℝ} (_ : 0 ≤ α₀) (_ : 0 < α₁) (_ : (G.S.L : ℝ) ^ 2 * α₀ ≤ c) (_ : (G.S.L : ℝ) * α₁ ≤ c)
      (UY U₀ : Config N (SequenceAverages.N0 G.T)) (F : Form1 N (SequenceAverages.N0 G.T)),
      (∀ k : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k},
        cube0 G.S G.n k.1 ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) →
        CubePairRep Q (G.n + 1) (Nat.lt_of_lt_of_le (Fin.last G.n).2 (Nat.succ_le_of_lt G.hn)) (cube0 G.S G.n k.1)
            α₀ α₁ (restrictPair G.S (cube0 G.S G.n k.1) UY (current (aC G.S) hG UY))
            (restrictSupport G.S (fineSet G.S (cube0 G.S G.n k.1)) U₀) (restrictForm G.S (cube0 G.S G.n k.1) F) ∧
          ∃ g : Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ y : BPt (derivedSeq G.S hG Q.P Q.mc (G.n + 1)
                (Nat.lt_of_lt_of_le (Fin.last G.n).2 (Nat.succ_le_of_lt G.hn)) Q.mc_le (cube0 G.S G.n k.1)),
              g (crd G.S 0 y.val.2) = 1) ∧
            ∀ μ x, x ∈ bondsOf (fineSet G.S (cube0 G.S G.n k.1)) μ →
              derivedMinimiser G.S hG Q.P Q.mc (G.n + 1) (Nat.lt_of_lt_of_le (Fin.last G.n).2 (Nat.succ_le_of_lt G.hn))
                Q.mc_le Q.m₁_le (cube0 G.S G.n k.1) U₀ UY μ x = (UY.gauge g) μ x) →
      ∀ k' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k},
        cube0 G.S' G.n k'.1 ⊆ tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
          (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) →
        CubePairRep Q' (G.n + 1) (Nat.lt_of_lt_of_le (Fin.last G.n).2 (Nat.succ_le_of_lt G.hn')) (cube0 G.S' G.n k'.1)
            α₀ α₁ (restrictPair G.S' (cube0 G.S' G.n k'.1) (G.cfgT UY) (current (aC G.S') hG (G.cfgT UY)))
            (restrictSupport G.S' (fineSet G.S' (cube0 G.S' G.n k'.1)) (G.cfgT U₀))
            (restrictForm G.S' (cube0 G.S' G.n k'.1) (G.τ.transportF1 G.X F)) ∧
          ∃ g' : Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ y : BPt (derivedSeq G.S' hG Q'.P Q'.mc (G.n + 1)
                (Nat.lt_of_lt_of_le (Fin.last G.n).2 (Nat.succ_le_of_lt G.hn')) Q'.mc_le (cube0 G.S' G.n k'.1)),
              g' (crd G.S' 0 y.val.2) = 1) ∧
            ∀ μ x, x ∈ bondsOf (fineSet G.S' (cube0 G.S' G.n k'.1)) μ →
              derivedMinimiser G.S' hG Q'.P Q'.mc (G.n + 1)
                (Nat.lt_of_lt_of_le (Fin.last G.n).2 (Nat.succ_le_of_lt G.hn')) Q'.mc_le Q'.m₁_le
                (cube0 G.S' G.n k'.1) (G.cfgT U₀) (G.cfgT UY) μ x = ((G.cfgT UY).gauge g') μ x := by
  obtain ⟨c, C, r, hc, hC, hr, hCI⟩ := WGrid.cube_inputs_transported' Gg hG hGc hconn h₀ hh R₀ P₀ hP₀
  refine ⟨c, C, r, hc, hC, hr, ?_⟩
  intro G hGh hmM hvd hdN hdN' h10 h10' Q Q' hmcS hQ' hP hPC1 hPC2 hSz hMesh hϱ hTor hTor' hNj hNj' hL₀ hSame hϱb
    hMc hab hab' hMs hMs' hsm hsm' Y hR hT2 hT2X α₀ α₁ h0 h1 hc0 hc1 UY U₀ F hq ⟨k', hk'⟩ hk'0
  subst hQ'
  have hmcM : Q.mc + 1 ≤ G.S.mM := by
    by_contra hcon
    have e1 : G.S.L ^ G.S.mM ≤ G.S.L ^ Q.mc := Nat.pow_le_pow_right G.S.Lpos (by omega)
    have e2 : G.S.L ^ Q.mc < 2 * (27 + G.S.L) * G.S.L ^ Q.mc :=
      lt_mul_of_one_lt_left (pow_pos G.S.Lpos _) (by omega)
    exact lt_irrefl _ ((e2.trans_le hMc).trans_le e1)
  -- the preimage cube `□`, with `□₀ ⊂ Y^{∼−2}`
  obtain ⟨k, hd, hkX, hgood, himg, hk0⟩ := WGrid.cube_pre_two hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' hsm hsm'
    hR hT2 hT2X k' hk' hk'0
  obtain ⟨hrep, g, hg1, hgD⟩ := hq ⟨k, hgood⟩ hk0
  -- the representative of `□'₀` and the derived minimisers of `□₀` and `□'₀` (`cube_inputs_transported'`)
  have hCIk := hCI G hGh hmM hvd hdN hdN' h10 h10' Q hmcS hP hPC1 hPC2 hmcM hSz hMesh hϱ hTor hTor' k hd hkX hNj hNj'
    UY U₀ F hrep hL₀ hSame hϱb hMc h0 h1 hc0 hc1
  subst himg
  refine ⟨hCIk.1, ?_⟩
  -- the derived minimiser at the transported data (`hder_transported`)
  obtain ⟨hΩ, hΩX⟩ := WGrid.cube0_minimal hmM hvd hdN hdN' h10 h10' Q hmcS k hd hkX
  obtain ⟨hWX, hWW⟩ := WGrid.cube0_map hmM hvd hdN hdN' h10 h10' k hd hkX
  have hm' : G.n + 1 ≤ G.T'.k := by rw [show G.T'.k = G.S'.k from rfl, G.hk]; exact G.hjk
  have hDM' : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cube0 G.S G.n k) μ →
      derivedMinimiser G.S' hG (Q.P.recast G.hL) Q.mc (G.n + 1) hm' hmcS Q.m₁_le
          (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) (G.cfgT U₀) (G.cfgT UY) (G.τ.σ μ) (G.τ.map x) =
        derivedMinimiser G.S hG Q.P Q.mc (G.n + 1) G.hjk Q.mc_le Q.m₁_le (cube0 G.S G.n k) U₀ UY μ x := by
    intro μ x hx
    have e := hCIk.2 μ x hx
    have e1 := congrFun (congrFun (derivedMinimiser_restrict G.S' (Q.P.recast G.hL) Q.mc (G.n + 1) hm' hmcS Q.m₁_le
      (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) (G.cfgT U₀) (G.cfgT UY)) (G.τ.σ μ)) (G.τ.map x)
    have e2 := congrFun (congrFun (derivedMinimiser_restrict G.S Q.P Q.mc (G.n + 1) G.hjk Q.mc_le Q.m₁_le
      (cube0 G.S G.n k) U₀ UY) μ) x
    exact e1.symm.trans (e.trans e2)
  exact WGrid.hder_transported G G.hjk hm' Q.mc_le hmcS (cube0 G.S G.n k)
    (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) hΩ hΩX (by omega) hWX hWW UY g hg1 _ _
    (fun μ x hx => hgD μ x hx) hDM'

end WGrid

end GridMaps
end CoreLean
